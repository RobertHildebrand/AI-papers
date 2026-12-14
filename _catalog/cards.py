"""Additional papers and galleries, and links to accompany the indexed results."""
from html import escape
import json
from pathlib import Path

folder = Path(__file__).parent
entries = json.loads((folder / 'entries.json').read_text())
links = json.loads((folder / 'links.json').read_text())


def actions(items, pdf_icon=''):
    return ' '.join(
        f'<a href="{escape(url)}">{pdf_icon if text == "PDF" else ""}{escape(text)}</a>'
        for url, text in items
    )


def render(item, number, pdf_icon):
    key = item['id']
    topic = escape(item['topic'])
    title = escape(item['title'])
    summary = escape(item['summary'])
    if 'gallery' in item:
        g = {k: escape(v) for k,v in item['gallery'].items()}
        side = f"""<a class="gallery" href="{g['url']}">
        <img src="{g['poster']}" alt="{g['alt']}" width="560" height="315" loading="lazy">
        <span>{g['label']} ↗</span></a>"""
    else:
        label, heading, copy = map(escape,item['aside'])
        side = f'<aside><div class="eyebrow">{label}</div><h3>{heading}</h3><p>{copy}</p></aside>'
    return f"""<article id="{key}" data-topic="{topic}"><div class="entry">
    <div class="number">{number:02d}</div><div class="copy"><div class="topic">{topic}</div>
    <h2><a href="#{key}">{title}</a></h2><p>{summary}</p>
    <div class="actions">{actions(item['links'],pdf_icon)}</div>
    <div class="credit">{escape(item['credit'])}</div></div>
    {side}</div></article>"""
