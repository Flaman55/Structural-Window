import os
import re
import math

# ==============================================================================
# PATH CONFIGURATION (adjust to your own machine)
# ==============================================================================
KATALOG_WEJSCIOWY = r"H:\Prime_Storage\STORAGE_BIG\10p19"   # Folder with the REPORT_GAP_... files
PLIK_WYJSCIOWY     = r"./wyniki_legendre.txt" # Where to save the confirmed numbers

# List of files to process in this session
PLIK_LISTA = [
    "RAPORT_PROZNI_10p19_off_0.txt",
    "RAPORT_PROZNI_10p19_off_1.01G.txt"
]


def parsuj_skrot_offsetu(skrot_str):
    """Converts suffixes like G, M, K, or plain numbers into an int."""
    skrot_str = skrot_str.upper().strip()
    if not skrot_str:
        return 0

    mnoznik = 1
    if skrot_str.endswith('G'):
        mnoznik = 10**9
        skrot_str = skrot_str[:-1]
    elif skrot_str.endswith('M'):
        mnoznik = 10**6
        skrot_str = skrot_str[:-1]
    elif skrot_str.endswith('K'):
        mnoznik = 10**3
        skrot_str = skrot_str[:-1]

    try:
        return int(float(skrot_str) * mnoznik)
    except ValueError:
        return 0


def analizuj_pliki_legendre():
    print("=" * 70)
    print("      LEGENDRE'S CONJECTURE VERIFICATION SCRIPT FOR LEVEL 10^19")
    print("=" * 70)

    # Compile a regex to pull the real-prime address out of a line
    # We're looking for the pattern: text | real_number
    linia_pattern = re.compile(r"^\s*\+\d+\s*\|\s*(\d+)")

    # Open the output file for (overwrite) writing, with cp1250 encoding for Windows
    with open(PLIK_WYJSCIOWY, "w", encoding="cp1250", errors="ignore") as f_out:
        f_out.write("=" * 80 + "\n")
        f_out.write(" LEGENDRE'S CONJECTURE CONFIRMATION REPORT (BEYOND PRIMESIEVE'S REACH)\n")
        f_out.write("=" * 80 + "\n\n")

        for nazwa_pliku in PLIK_LISTA:
            sciezka_pelna = os.path.join(KATALOG_WEJSCIOWY, nazwa_pliku)
            if not os.path.exists(sciezka_pelna):
                print(f"[-] File not found: {nazwa_pliku} at path {KATALOG_WEJSCIOWY}. Skipping.")
                continue

            print(f"[+] Processing file: {nazwa_pliku}")

            # Try to extract the base offset from the file name
            # We're looking for everything after '_off_' up to '.txt'
            match_off = re.search(r"_off_(.*?)\.txt", nazwa_pliku)
            offset_bazowy_nazwa = 0
            if match_off:
                offset_bazowy_nazwa = parsuj_skrot_offsetu(match_off.group(1))

            f_out.write(f"--- FILE ANALYSIS: {nazwa_pliku} (detected base offset: {offset_bazowy_nazwa:,}) ---\n")

            licznik_trafien = 0
            # CHANGE: added cp1250 encoding and ignoring of inconsistent bytes
            with open(sciezka_pelna, "r", encoding="cp1250", errors="ignore") as f_in:
                for linia in f_in:
                    match = linia_pattern.search(linia)
                    if match:
                        # Extract the clean, identified prime number
                        p_real = int(match.group(1))

                        # Compute the associated 'n' for Legendre's conjecture
                        # Prime p must satisfy: n^2 < p < (n+1)^2
                        # So n = floor(sqrt(p))
                        n_legendre = int(math.isqrt(p_real))

                        # Boundary check, for certainty
                        n_kwadrat = n_legendre ** 2
                        n_plus_1_kwadrat = (n_legendre + 1) ** 2

                        if n_kwadrat < p_real < n_plus_1_kwadrat:
                            f_out.write(
                                f"Prime number: {p_real}\n"
                                f"  -> Proves the conjecture for n = {n_legendre:,}\n"
                                f"  -> Legendre interval: ({n_kwadrat:,} , {n_plus_1_kwadrat:,})\n"
                                f"------------------------------------------------------------------------\n"
                            )
                            licznik_trafien += 1

            print(f"[+] Finished file {nazwa_pliku}. Saved {licznik_trafien} Legendre proofs.")
            f_out.write(f"Finished analyzing the file. Proofs found in this window: {licznik_trafien}\n\n")

    print("\n[SUCCESS] Full report generated at:", PLIK_WYJSCIOWY)
    print("=" * 70)

if __name__ == "__main__":
    analizuj_pliki_legendre()
