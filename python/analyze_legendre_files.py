import os
import re
import math

# ==============================================================================
# PATH CONFIGURATION (adjust to your own machine)
# ==============================================================================
INPUT_DIR = r"H:\Prime_Storage\STORAGE_BIG\10p19"   # Folder with the REPORT_GAP_... files
OUTPUT_FILE     = r"./legendre_results.txt" # Where to save the confirmed numbers

# List of files to process
FILE_LIST = [
    "REPORT_GAP_10p19_off_0.txt",
    "REPORT_GAP_10p19_off_1.01G.txt"
]


def parse_offset_suffix(suffix_str):
    """Converts suffixes like G, M, K, or plain numbers into an int."""
    suffix_str = suffix_str.upper().strip()
    if not suffix_str:
        return 0

    multiplier = 1
    if suffix_str.endswith('G'):
        multiplier = 10**9
        suffix_str = suffix_str[:-1]
    elif suffix_str.endswith('M'):
        multiplier = 10**6
        suffix_str = suffix_str[:-1]
    elif suffix_str.endswith('K'):
        multiplier = 10**3
        suffix_str = suffix_str[:-1]

    try:
        return int(float(suffix_str) * multiplier)
    except ValueError:
        return 0


def analyze_legendre_files():
    print("=" * 70)
    print("      LEGENDRE'S CONJECTURE VERIFICATION SCRIPT FOR LEVEL 10^19")
    print("=" * 70)

    # Compile a regex to pull the real-prime address out of a line
    # We're looking for the pattern: text | real_number
    line_pattern = re.compile(r"^\s*\+\d+\s*\|\s*(\d+)")

    # Open the output file for (overwrite) writing, with cp1250 encoding for Windows
    with open(OUTPUT_FILE, "w", encoding="cp1250", errors="ignore") as f_out:
        f_out.write("=" * 80 + "\n")
        f_out.write(" LEGENDRE'S CONJECTURE CONFIRMATION REPORT (BEYOND PRIMESIEVE'S REACH)\n")
        f_out.write("=" * 80 + "\n\n")

        for file_name in FILE_LIST:
            full_path = os.path.join(INPUT_DIR, file_name)
            if not os.path.exists(full_path):
                print(f"[-] File not found: {file_name} at path {INPUT_DIR}. Skipping.")
                continue

            print(f"[+] Processing file: {file_name}")

            # Try to extract the base offset from the file name
            # We're looking for everything after '_off_' up to '.txt'
            match_off = re.search(r"_off_(.*?)\.txt", file_name)
            base_offset = 0
            if match_off:
                base_offset = parse_offset_suffix(match_off.group(1))

            f_out.write(f"--- FILE ANALYSIS: {file_name} (detected base offset: {base_offset:,}) ---\n")

            hit_count = 0
            # cp1250 encoding, ignoring inconsistent bytes
            with open(full_path, "r", encoding="cp1250", errors="ignore") as f_in:
                for line in f_in:
                    match = line_pattern.search(line)
                    if match:
                        # Extract the clean, identified prime number
                        p_real = int(match.group(1))

                        # Compute the associated 'n' for Legendre's conjecture
                        # Prime p must satisfy: n^2 < p < (n+1)^2
                        # So n = floor(sqrt(p))
                        n_legendre = int(math.isqrt(p_real))

                        # Boundary check, for certainty
                        n_squared = n_legendre ** 2
                        n_plus_1_squared = (n_legendre + 1) ** 2

                        if n_squared < p_real < n_plus_1_squared:
                            f_out.write(
                                f"Prime number: {p_real}\n"
                                f"  -> Proves the conjecture for n = {n_legendre:,}\n"
                                f"  -> Legendre interval: ({n_squared:,} , {n_plus_1_squared:,})\n"
                                f"------------------------------------------------------------------------\n"
                            )
                            hit_count += 1

            print(f"[+] Finished file {file_name}. Saved {hit_count} Legendre proofs.")
            f_out.write(f"Finished analyzing the file. Proofs found in this window: {hit_count}\n\n")

    print("\n[SUCCESS] Full report generated at:", OUTPUT_FILE)
    print("=" * 70)

if __name__ == "__main__":
    analyze_legendre_files()
