import fitz

def pdf_page_to_png(pdf_path, output_path, page_number=0, dpi=300):
    doc = fitz.open(pdf_path)
    page = doc[page_number]

    # Render directly at high DPI (300 DPI ensures crisp vector anti-aliasing)
    # Automatically preserves exact aspect ratio without X/Y stretching
    pix = page.get_pixmap(dpi=dpi, alpha=False)

    pix.save(output_path)
    doc.close()

pdf_page_to_png(
    pdf_path="planner.pdf",
    output_path="R move cv.png",
    page_number=87,
    dpi=300
)

#506, 509, 510
#1765, 1766, 1767, 1769
#2903

#2, #1118, #1236

#675, 678, 679, 680, 681, 682