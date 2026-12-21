{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenSpectrumCoordinates where

-- The two η-actions ending in stem 11 in coordinates. The element
-- selected by an odd residue or by the third bit is canonical, even
-- without fixing a generator of the cyclic target.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import SpectrumCharts using (G; from-base)
open SpectrumCharts.Products using (image)
open import MuClassification using (Candidate)
open import SixClassification using (P)
import NineClassification as Basis
import TenthComplete as Ten
import MuProduct as M
import ElevenComplete as Eleven
import ElevenCoordinates
import ElevenSpectrumEta
open IsGroupHom using (pres1; pres·)

parity : Fin 6 → Fin 2
parity (0 , _) = 0 , tt
parity (1 , _) = 1 , tt
parity (2 , _) = 0 , tt
parity (3 , _) = 1 , tt
parity (4 , _) = 0 , tt
parity (5 , _) = 1 , tt
parity (6 , ())

times-252 : Fin 2 → Fin 504
times-252 = ℤ/2-elim {A = λ _ → Fin 504} (0 , tt) (252 , tt)

module At (k : ℕ) where
  open ElevenSpectrumEta.At k
  private
    module A = GroupStr (snd (G 11 k))
    f = compGroupHom (GroupEquiv→GroupHom (Ten.spectrum (1 + k))) (Eta.by-right η)

  value : Fin 2 → fst (G 11 k)
  value = ℤ/2-elim {A = λ _ → fst (G 11 k)} A.1g μη²

  private
    abstract
      one : fst f (1 , tt) ≡ μη²
      one = cong (λ z → Eta.product z η) (Ten.Spectrum.residue-one (1 + k)) ∙ generator

      three : fst f (3 , tt) ≡ μη²
      three = cong (λ z → Eta.product z η) (Ten.Spectrum.residue-three (1 + k)) ∙ μη·η

      four : fst f (4 , tt) ≡ A.1g
      four = cong (λ z → Eta.product z η) (Ten.Spectrum.residue-four (1 + k)) ∙ β₁·η

  abstract
    η-action : (n : Fin 6) →
      Eta.product (fst (fst (Ten.spectrum (1 + k))) n) η ≡ value (parity n)
    η-action (0 , _) = pres1 (snd f)
    η-action (1 , _) = one
    η-action (2 , _) = pres· (snd f) (4 , tt) (4 , tt) ∙ cong₂ A._·_ four four ∙ A.·IdR _
    η-action (3 , _) = three
    η-action (4 , _) = four
    η-action (5 , _) = pres· (snd f) (1 , tt) (4 , tt) ∙ cong₂ A._·_ one four ∙ A.·IdR _
    η-action (6 , ())

    η²-action : (c : Candidate) (v : fst P) →
      Square.product (fst (fst (Basis.spectrum c (2 + k))) v) η² ≡ value (snd (snd v))
    η²-action c v = action² (fst (fst (Basis.stable c)) v)
      ∙ cong (image 11 k) (Plane.action v) ∙ bit (snd (snd v))
      where
      module Plane = M.EtaSquaredPlane c
      bit : (i : Fin 2) → image 11 k (Plane.read i) ≡ value i
      bit = ℤ/2-elim {A = λ i → image 11 k (Plane.read i) ≡ value i}
        (pres1 (snd (from-base 11 k))) refl

  module Marked (d : Eleven.Candidate) (w : Eleven.Root) where
    chart = Eleven.Spectrum.marked k d w

    abstract
      identify : (i : Fin 2) → value i ≡ fst (fst chart) (times-252 i)
      identify = ℤ/2-elim {A = λ i → value i ≡ fst (fst chart) (times-252 i)}
        (sym (pres1 (snd chart))) (sym (cong (image 11 k) (ElevenCoordinates.At.half d w)))

      degree-ten : (n : Fin 6) →
        Eta.product (fst (fst (Ten.spectrum (1 + k))) n) η ≡
          fst (fst chart) (times-252 (parity n))
      degree-ten n = η-action n ∙ identify (parity n)

      degree-nine : (c : Candidate) (v : fst P) →
        Square.product (fst (fst (Basis.spectrum c (2 + k))) v) η² ≡
          fst (fst chart) (times-252 (snd (snd v)))
      degree-nine c v = η²-action c v ∙ identify (snd (snd v))
