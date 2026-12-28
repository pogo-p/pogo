# Installs a pogo release, cvc5 bundled, for Windows:
#   irm https://raw.githubusercontent.com/pogo-p/pogo/main/install.ps1 | iex
# $env:POGO_VERSION picks a release (default: the latest), $env:POGO_BIN where pogo.exe goes
# (default: %LOCALAPPDATA%\Programs\pogo).
& {
    $ErrorActionPreference = 'Stop'
    $ProgressPreference = 'SilentlyContinue' # Windows PowerShell's progress bar slows downloads
    $repo = 'pogo-p/pogo'
    $bin = if ($env:POGO_BIN) { $env:POGO_BIN } else { Join-Path $env:LOCALAPPDATA 'Programs\pogo' }

    # PROCESSOR_ARCHITEW6432 is the machine's own in a 32-bit PowerShell
    $cpu = if ($env:PROCESSOR_ARCHITEW6432) { $env:PROCESSOR_ARCHITEW6432 } else { $env:PROCESSOR_ARCHITECTURE }
    $arch = switch ($cpu) {
        'AMD64' { 'amd64' }
        'ARM64' { 'arm64' }
        default { throw "no pogo binary for $cpu" }
    }

    $version = $env:POGO_VERSION
    if (-not $version) { $version = (Invoke-RestMethod "https://api.github.com/repos/$repo/releases/latest").tag_name }
    $version = $version -replace '^v', ''

    $name = "pogo_${version}_windows_$arch"
    $tmp = Join-Path ([IO.Path]::GetTempPath()) "pogo-$([guid]::NewGuid())"
    New-Item -ItemType Directory $tmp | Out-Null
    try {
        Write-Host "downloading pogo $version for windows/$arch"
        foreach ($f in "$name.zip", 'checksums.txt') {
            Invoke-WebRequest -UseBasicParsing "https://github.com/$repo/releases/download/v$version/$f" -OutFile (Join-Path $tmp $f)
        }

        $zip = Join-Path $tmp "$name.zip"
        $got = (Get-FileHash -Algorithm SHA256 $zip).Hash.ToLower()
        if ((Get-Content (Join-Path $tmp 'checksums.txt')) -cnotcontains "$got  $name.zip") {
            throw "$name.zip doesn't match its checksum"
        }

        Expand-Archive $zip -DestinationPath $tmp
        New-Item -ItemType Directory -Force $bin | Out-Null
        Copy-Item -Force (Join-Path (Join-Path $tmp $name) 'pogo.exe') $bin
    } finally {
        Remove-Item -Recurse -Force $tmp
    }
    Write-Host "installed $(Join-Path $bin 'pogo.exe')"
    if (($env:PATH -split [IO.Path]::PathSeparator) -notcontains $bin) {
        Write-Host "add $bin to your PATH to run it as pogo"
    }
}
