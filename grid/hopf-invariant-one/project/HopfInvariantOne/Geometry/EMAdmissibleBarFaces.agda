{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleBarFaces where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; zero)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (+ₖ-syntax)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; ΩEM+1→EM; ΩEM+1→EM-hom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; _+ₕ_)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ColoredJoinParameters as Path
import HopfInvariantOne.Geometry.EMAdmissiblePrimitive as Gen

module At (n : ℕ) where
  X = EM ℤ/2 n
  module P = Path.At (EM ℤ/2 (suc n)) (0ₖ {G = ℤ/2} (suc n)) using (Loop; Loops; face; first-face; last-face; interior-face)
  module G = Gen.At n using (module U; Primitive; pull; word; binary-power)
  EMs : ℕ → Type₀
  EMs s = F.Fin s → X
  decode : (s : ℕ) → P.Loops s → EMs s
  decode s xs i = ΩEM+1→EM {G = ℤ/2} n (xs i)
  equivalence : (s : ℕ) → P.Loops s ≃ EMs s
  equivalence s = isoToEquiv (codomainIsoDep λ (_ : F.Fin s) → invIso (Iso-EM-ΩEM+1 n))
  face : {s : ℕ} → F.Fin (suc (suc s)) → EMs (suc s) → EMs s
  face {zero} i xs ()
  face {suc s} F.zero xs j = xs (F.suc j)
  face {suc s} (F.suc i) xs (F.suc j) = face i (λ k → xs (F.suc k)) j
  face {suc s} (F.suc F.zero) xs F.zero = xs F.zero +[ n ]ₖ xs (F.suc F.zero)
  face {suc s} (F.suc (F.suc i)) xs F.zero = xs F.zero
  commutes : (s : ℕ) (i : F.Fin (suc (suc s))) (xs : P.Loops (suc s)) (j : F.Fin s) →
    decode s (P.face i xs) j ≡ face i (decode (suc s) xs) j
  commutes zero i xs ()
  commutes (suc s) F.zero xs j = refl
  commutes (suc s) (F.suc i) xs (F.suc j) = commutes s i (λ k → xs (F.suc k)) j
  commutes (suc s) (F.suc F.zero) xs F.zero = ΩEM+1→EM-hom n (xs F.zero) (xs (F.suc F.zero))
  commutes (suc s) (F.suc (F.suc i)) xs F.zero = refl
  on-classes : (s d : ℕ) (i : F.Fin (suc (suc s))) (c : coHom d ℤ/2 (EMs s)) →
    coHomFun d (P.face i) (coHomFun d (decode s) c) ≡ coHomFun d (decode (suc s)) (coHomFun d (face i) c)
  on-classes s d i = ST.elim (λ _ → ST.isSetPathImplicit) λ c → cong ST.∣_∣₂ (funExt λ xs → cong c (funExt (commutes s i xs)))
  read : (s : ℕ) (j : F.Fin s) (v : G.U.C.Class) → coHom (v .fst) ℤ/2 (P.Loops s)
  read s j v = coHomFun (v .fst) (λ xs → decode s xs j) (v .snd)
  first : (s : ℕ) (j : F.Fin s) (v : G.U.C.Class) → coHomFun (v .fst) (P.face F.zero) (read s j v) ≡ read (suc s) (F.suc j) v
  first s j (d , c) = ST.elim {B = λ x → coHomFun d (P.face F.zero) (read s j (d , x)) ≡ read (suc s) (F.suc j) (d , x)} (λ _ → ST.isSetPathImplicit) (λ f → cong ST.∣_∣₂ (funExt λ xs → cong (λ l → f (ΩEM+1→EM n l)) (P.first-face s xs j))) c
  last : (s : ℕ) (j : F.Fin s) (v : G.U.C.Class) → coHomFun (v .fst) (P.face (F.fromℕ (suc s))) (read s j v) ≡ read (suc s) (F.weakenFin j) v
  last s j (d , c) = ST.elim {B = λ x → coHomFun d (P.face (F.fromℕ (suc s))) (read s j (d , x)) ≡ read (suc s) (F.weakenFin j) (d , x)} (λ _ → ST.isSetPathImplicit) (λ f → cong ST.∣_∣₂ (funExt λ xs → cong (λ l → f (ΩEM+1→EM n l)) (P.last-face s xs j))) c
  interior : (s : ℕ) (j : F.Fin s) (v : G.U.C.Class) → G.Primitive v →
    coHomFun (v .fst) (P.face (F.suc (F.weakenFin j))) (read s j v) ≡ read (suc s) (F.weakenFin j) v +ₕ read (suc s) (F.suc j) v
  interior s j v law = merges (v .snd) ∙ G.pull (λ xs → decode (suc s) xs (F.weakenFin j)) (λ xs → decode (suc s) xs (F.suc j)) v law
    where
    left right : P.Loops (suc s) → X
    left xs = decode (suc s) xs (F.weakenFin j)
    right xs = decode (suc s) xs (F.suc j)
    merges : (c : coHom (v .fst) ℤ/2 X) →
      coHomFun (v .fst) (P.face (F.suc (F.weakenFin j))) (read s j (v .fst , c)) ≡ coHomFun (v .fst) (λ xs → left xs +[ n ]ₖ right xs) c
    merges = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ xs →
      cong f (cong (ΩEM+1→EM {G = ℤ/2} n) (P.interior-face j xs) ∙ ΩEM+1→EM-hom n (xs (F.weakenFin j)) (xs (F.suc j))))
