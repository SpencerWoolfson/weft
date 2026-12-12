//! Interactive net walk in the terminal (ratatui).
//!
//! See the graph with colors and shapes. Move over active edges, Enter to fire one.

use std::io::{self, Stdout, stdout};

use crossterm::event::{self, Event, KeyCode, KeyEventKind};
use crossterm::execute;
use crossterm::terminal::{
    EnterAlternateScreen, LeaveAlternateScreen, disable_raw_mode, enable_raw_mode,
};
use ratatui::backend::CrosstermBackend;
use ratatui::layout::{Constraint, Direction, Layout, Rect};
use ratatui::style::{Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Borders, List, ListItem, Paragraph, Wrap};
use ratatui::{Frame, Terminal};

use crate::net::NoTrace;
use crate::net::Slot;
use crate::singlethread::{Heap, Net, VecHeap, step, step_at};
use crate::syntax::Program;

use super::graph::{GraphView, NodeId, snapshot};

struct App {
    program: Program,
    net: Net<VecHeap>,
    root: Slot,
    selected: usize,
    step: u64,
    status: String,
}

impl App {
    fn view(&self) -> GraphView {
        let root_text = self
            .program
            .readback(&self.net, self.net.heap.get(self.root));
        snapshot(&self.net, self.root, Some(&self.program.names), root_text)
    }

    fn clamp_sel(&mut self, n: usize) {
        if n == 0 {
            self.selected = 0;
        } else {
            self.selected = self.selected.min(n - 1);
        }
    }

    fn fire_selected(&mut self) {
        let n = self.net.redexes.len();
        if n == 0 {
            self.status = "done — no active edges".into();
            return;
        }
        self.clamp_sel(n);
        let i = self.selected;
        if step_at(&mut self.net, &self.program.book, &mut NoTrace, i) {
            self.step += 1;
            self.status = format!("fired active edge {i}");
            self.clamp_sel(self.net.redexes.len());
        } else {
            self.status = "could not fire that edge".into();
        }
    }

    fn fire_next(&mut self) {
        if step(&mut self.net, &self.program.book, &mut NoTrace) {
            self.step += 1;
            self.status = "fired next (shrink-first)".into();
            self.clamp_sel(self.net.redexes.len());
        } else {
            self.status = "done — no active edges".into();
        }
    }

    fn run_rest(&mut self) {
        let mut n = 0u64;
        while step(&mut self.net, &self.program.book, &mut NoTrace) {
            n += 1;
            self.step += 1;
            if n > 100_000 {
                self.status = "stopped after 100k auto steps".into();
                self.clamp_sel(self.net.redexes.len());
                return;
            }
        }
        self.status = format!("ran {n} steps to normal form");
        self.selected = 0;
    }
}

/// Run the interactive walker. Restores the terminal on exit.
pub fn walk(program: Program, book_main: u32) -> io::Result<()> {
    let (net, root) = crate::singlethread::boot(&program.book, book_main);
    let mut app = App {
        program,
        net,
        root,
        selected: 0,
        step: 0,
        status: "j/k select · Enter fire · a next · A run · q quit".into(),
    };

    let mut terminal = setup()?;
    let result = run_loop(&mut terminal, &mut app);
    teardown(&mut terminal)?;
    if let Ok(root_txt) = result {
        println!("{root_txt}");
    }
    Ok(())
}

fn setup() -> io::Result<Terminal<CrosstermBackend<Stdout>>> {
    enable_raw_mode()?;
    let mut out = stdout();
    execute!(out, EnterAlternateScreen)?;
    Terminal::new(CrosstermBackend::new(out))
}

fn teardown(terminal: &mut Terminal<CrosstermBackend<Stdout>>) -> io::Result<()> {
    disable_raw_mode()?;
    execute!(terminal.backend_mut(), LeaveAlternateScreen)?;
    terminal.show_cursor()?;
    Ok(())
}

fn run_loop(
    terminal: &mut Terminal<CrosstermBackend<Stdout>>,
    app: &mut App,
) -> io::Result<String> {
    loop {
        let view = app.view();
        terminal.draw(|f| draw(f, app, &view))?;

        let Event::Key(key) = event::read()? else {
            continue;
        };
        if key.kind != KeyEventKind::Press {
            continue;
        }
        match key.code {
            KeyCode::Char('q') | KeyCode::Esc => break,
            KeyCode::Char('j') | KeyCode::Down => {
                let n = app.net.redexes.len();
                if n > 0 {
                    app.selected = (app.selected + 1) % n;
                }
            }
            KeyCode::Char('k') | KeyCode::Up => {
                let n = app.net.redexes.len();
                if n > 0 {
                    app.selected = (app.selected + n - 1) % n;
                }
            }
            KeyCode::Enter | KeyCode::Char(' ') => app.fire_selected(),
            KeyCode::Char('a') => app.fire_next(),
            KeyCode::Char('A') => app.run_rest(),
            _ => {}
        }
    }
    Ok(app.program.readback(&app.net, app.net.heap.get(app.root)))
}

fn draw(f: &mut Frame, app: &App, view: &GraphView) {
    let chunks = Layout::default()
        .direction(Direction::Vertical)
        .constraints([
            Constraint::Min(10),
            Constraint::Length(10),
            Constraint::Length(3),
        ])
        .split(f.area());

    draw_graph(f, chunks[0], view, app.selected);
    draw_actives(f, chunks[1], view, app.selected);
    draw_status(f, chunks[2], app, view);
}

fn draw_graph(f: &mut Frame, area: Rect, view: &GraphView, selected: usize) {
    // Readable layout: primer + agents by distance from ROOT + active meetings as A ══[n]══ B.
    // (The old free-drawn canvas was hard to parse.)
    let mut lines: Vec<Line> = Vec::new();
    lines.push(Line::from(vec![
        Span::styled(
            "How to read: ",
            Style::default().add_modifier(Modifier::BOLD),
        ),
        Span::raw("shapes are agents; an "),
        Span::styled(
            "active edge",
            Style::default().fg(ratatui::style::Color::Red),
        ),
        Span::raw(" is two agents about to interact. Pick one in the list below."),
    ]));
    lines.push(Line::from(Span::styled(
        "  ◇ pair/λ   ◆ copy   ⊕ op   ? branch   ▪ number   @ def   ∅ erase   ○ result wire",
        Style::default().fg(ratatui::style::Color::DarkGray),
    )));
    lines.push(Line::from(""));

    let max_depth = view.nodes.iter().map(|n| n.depth).max().unwrap_or(0);
    for d in 0..=max_depth {
        let at: Vec<_> = view.nodes.iter().filter(|n| n.depth == d).collect();
        if at.is_empty() {
            continue;
        }
        let where_ = match d {
            0 => "result".to_string(),
            1 => "touching the result".into(),
            _ => format!("step {d} out"),
        };
        let mut spans = vec![Span::styled(
            format!("{where_}: "),
            Style::default().fg(ratatui::style::Color::DarkGray),
        )];
        for n in at {
            let on_sel = view
                .actives
                .iter()
                .any(|ae| ae.index == selected && (ae.a == n.id || ae.b == n.id));
            let mut style = Style::default().fg(n.color);
            if on_sel {
                style = style.add_modifier(Modifier::BOLD | Modifier::REVERSED);
            }
            spans.push(Span::styled(format!("{} {}  ", n.glyph, n.label), style));
        }
        lines.push(Line::from(spans));
    }

    lines.push(Line::from(""));
    lines.push(Line::from(Span::styled(
        "Meetings ready to fire:",
        Style::default().add_modifier(Modifier::BOLD),
    )));
    if view.actives.is_empty() {
        lines.push(Line::from(Span::styled(
            "  (none — this is normal form)",
            Style::default().fg(ratatui::style::Color::DarkGray),
        )));
    } else {
        for ae in &view.actives {
            let (ga, ca, la) = node_bits(view, ae.a);
            let (gb, cb, lb) = node_bits(view, ae.b);
            let sel = ae.index == selected;
            let bridge = if sel { " ══" } else { " ──" };
            let bridge_end = if sel { "══ " } else { "── " };
            let idx_style = if sel {
                Style::default()
                    .fg(ratatui::style::Color::Red)
                    .add_modifier(Modifier::BOLD | Modifier::REVERSED)
            } else {
                Style::default().fg(ratatui::style::Color::LightRed)
            };
            lines.push(Line::from(vec![
                Span::raw("  "),
                Span::styled(format!("{ga} {la}"), Style::default().fg(ca)),
                Span::styled(bridge, idx_style),
                Span::styled(format!("[{}]", ae.index), idx_style),
                Span::styled(bridge_end, idx_style),
                Span::styled(format!("{gb} {lb}"), Style::default().fg(cb)),
                Span::styled(
                    format!("   {}", rule_hint(ae.rule)),
                    Style::default().fg(ratatui::style::Color::DarkGray),
                ),
            ]));
        }
    }

    let para = Paragraph::new(lines)
        .wrap(Wrap { trim: false })
        .block(Block::default().title(" net ").borders(Borders::ALL));
    f.render_widget(para, area);
}

fn node_bits(view: &GraphView, id: NodeId) -> (char, ratatui::style::Color, String) {
    view.nodes
        .iter()
        .find(|n| n.id == id)
        .map(|n| (n.glyph, n.color, n.label.clone()))
        .unwrap_or(('?', ratatui::style::Color::Gray, "?".into()))
}

fn rule_hint(rule: crate::net::Rule) -> &'static str {
    use crate::net::Rule::*;
    match rule {
        Erase | EraseLeaf => "erase",
        Annihilate => "same agents cancel",
        Commute => "slide past each other",
        Copy => "copy a value/def",
        Operate => "run an op",
        Branch => "pick a branch",
        Expand => "open a definition",
        IllTyped => "ill-typed",
    }
}

fn draw_actives(f: &mut Frame, area: Rect, view: &GraphView, selected: usize) {
    let items: Vec<ListItem> = if view.actives.is_empty() {
        vec![ListItem::new(Span::styled(
            "(no active edges — normal form)",
            Style::default().fg(ratatui::style::Color::DarkGray),
        ))]
    } else {
        view.actives
            .iter()
            .map(|ae| {
                let mark = if ae.index == selected { "▸ " } else { "  " };
                let line = format!("{mark}[{}] {}  ({:?})", ae.index, ae.label, ae.rule);
                let style = if ae.index == selected {
                    Style::default()
                        .fg(ratatui::style::Color::Red)
                        .add_modifier(Modifier::BOLD | Modifier::REVERSED)
                } else {
                    Style::default()
                };
                ListItem::new(Span::styled(line, style))
            })
            .collect()
    };
    let list = List::new(items).block(
        Block::default()
            .title(" pick one (j/k) · Enter fires it ")
            .borders(Borders::ALL),
    );
    f.render_widget(list, area);
}

fn draw_status(f: &mut Frame, area: Rect, app: &App, view: &GraphView) {
    let text = vec![
        Line::from(vec![
            Span::raw(format!(
                "step {}  live {}  queue {}  root ",
                app.step,
                view.live,
                view.actives.len()
            )),
            Span::styled(
                view.root_text.clone(),
                Style::default().fg(ratatui::style::Color::Green),
            ),
        ]),
        Line::from(Span::styled(
            app.status.clone(),
            Style::default().fg(ratatui::style::Color::Cyan),
        )),
    ];
    f.render_widget(
        Paragraph::new(text)
            .wrap(Wrap { trim: true })
            .block(Block::default().borders(Borders::ALL).title(" status ")),
        area,
    );
}
