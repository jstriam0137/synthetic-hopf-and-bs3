{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.SignRelatorValues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W

module Values {ℓK ℓG : Level} {K : Group ℓK} {G : Group ℓG}
  (k : GroupHom K G) (u : G .fst) (v : K .fst)
  (square : GroupStr._·_ (G .snd) u u ≡ k .fst v) where
  open C.Operations G
  private module K = GroupStr (K .snd)
  cancel-fourth : (x : G .fst) → x · inv (x · x) ≡ inv x
  cancel-fourth x = cong (x ·_) (invDistr x x)
    ∙ ·Assoc x (inv x) (inv x) ∙ cong (_· inv x) (·InvR x) ∙ ·IdL (inv x)
  binary : W.value G u 1g W.binary ≡ k .fst (K.inv v)
  binary = cong (λ x → (x · x) · inv ((u · u) · (u · u))) (·IdR u)
    ∙ cancel-fourth (u · u) ∙ cong inv square ∙ sym (IsGroupHom.presinv (k .snd) v)
  axial-e : W.value G 1g u W.axial-conjugate ≡ k .fst K.1g
  axial-e = ·IdR _ ∙ cong (_· inv u) (·IdR u) ∙ ·InvR u ∙ sym (IsGroupHom.pres1 (k .snd))
  axial-d : W.value G 1g u W.axial-fourth ≡ k .fst v
  axial-d = cong ((u · u) ·_) (cong inv (W.unit-value G (W.fourth W.first)) ∙ inv1g)
    ∙ ·IdR (u · u) ∙ square
  global-e : W.value G u u W.axial-conjugate ≡ k .fst v
  global-e = cong (_· u) (cancel-tail u u) ∙ square
  global-d : W.value G u u W.axial-fourth ≡ k .fst (K.inv v)
  global-d = cancel-fourth (u · u) ∙ cong inv square ∙ sym (IsGroupHom.presinv (k .snd) v)
