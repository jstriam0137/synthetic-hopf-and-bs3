{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; +-zero)
open import Cubical.Data.Bool using (Bool; true; false; _and_; _⊕_)
import Cubical.Data.Vec as V
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.CommRing.Polynomials.MultivariatePoly using (PolyCommRing)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.ProjectiveChronologicalPaths as Paths
import HopfInvariantOne.Algebra.ProjectiveMilnorWeightedPaths as Weighted

Grade = V.Vec ℕ
R : ℕ → CommRing ℓ-zero
R = PolyCommRing BoolCR
two-zero : ∀ n → let open CommRingStr (R n .snd) in 1r + 1r ≡ 0r
two-zero n = DS.base-add (V.replicate 0) true true ∙ DS.base-neutral (V.replicate 0)
monomial : ∀ {n} → Grade n → R n .fst
monomial v = DS.base v true
times : ∀ {n} → ℕ → Grade n → Grade n
times zero x = V.replicate 0
times (suc d) x = x +n-vec times d x
total : ∀ {n p} → V.Vec (Grade n) p → Grade p → Grade n
total V.[] V.[] = V.replicate 0
total (s V.∷ w) (a V.∷ ds) = times a s +n-vec total w ds

slots : ∀ n → V.Vec (Grade n) n
slots zero = V.[]
slots (suc n) = (1 V.∷ V.replicate 0) V.∷ V.map (0 V.∷_) (slots n)
private
  first : ∀ n a → times a (1 V.∷ V.replicate {n = n} 0) ≡ a V.∷ V.replicate 0
  first n zero = refl
  first n (suc a) = cong ((1 V.∷ V.replicate 0) +n-vec_) (first n a) ∙ cong (suc a V.∷_) (+n-vec-lid _)
  pad-times : ∀ {n} a (x : Grade n) → times a (0 V.∷ x) ≡ 0 V.∷ times a x
  pad-times zero x = refl
  pad-times (suc a) x = cong ((0 V.∷ x) +n-vec_) (pad-times a x)
  pad-total : ∀ {n p} (w : V.Vec (Grade n) p) ds → total (V.map (0 V.∷_) w) ds ≡ 0 V.∷ total w ds
  pad-total V.[] V.[] = refl
  pad-total (s V.∷ w) (a V.∷ ds) = cong₂ _+n-vec_ (pad-times a s) (pad-total w ds)

locates : ∀ {n} (ds : Grade n) → total (slots n) ds ≡ ds
locates V.[] = refl
locates {suc n} (a V.∷ ds) = cong₂ _+n-vec_ (first n a) (pad-total (slots n) ds ∙ cong (0 V.∷_) (locates ds)) ∙ cong₂ V._∷_ (+-zero a) (+n-vec-lid ds)

module At (n : ℕ) where
  open CommRingStr (R n .snd)
  module E = Exponentiation (R n)
  module W = Weighted.At (R n) (two-zero n) (Grade n) monomial using (factors; weighted; module F)
  private
    power : ∀ x a → monomial x E.^ a ≡ monomial (times a x)
    power x zero = refl
    power x (suc a) = cong (monomial x ·_) (power x a)
    factors : ∀ {p} (ss : V.Vec (Grade n) p) ds → W.factors ss ds ≡ monomial (total ss ds)
    factors V.[] V.[] = refl
    factors (s V.∷ ss) (a V.∷ ds) = cong₂ _·_ (power s a) (factors ss ds)
    gate : Bool → AbGroupHom Scalars Scalars
    gate true = (λ x → x) , makeIsGroupHom λ _ _ → refl
    gate false = (λ _ → false) , makeIsGroupHom λ _ _ → refl
    evaluated : ∀ b → gate b .fst true ≡ b
    evaluated false = refl
    evaluated true = refl
  coeff : Grade n → AbGroupHom (CommRing→AbGroup (R n)) Scalars
  coeff w = UP.⊕HIT→H-hom (Grade n) (λ _ → Bool) (λ _ → Scalars .snd) Scalars (λ ds → gate (Paths.Boolean.charges w ds))
  monomial-word : ∀ w ds → coeff w .fst (W.factors (slots n) ds) ≡ Paths.Boolean.charges w ds
  monomial-word w ds = cong (coeff w .fst) (factors (slots n) ds ∙ cong monomial (locates ds)) ∙ evaluated _
  geometric-coefficient : ∀ {r} (w : Grade n) (xs hs : Grade r) →
    coeff w .fst (W.F.forward (Weighted.list (slots n)) xs hs) ≡ Paths.Boolean.run w (λ ys → Paths.Boolean.match ys hs) xs
  geometric-coefficient w xs hs = cong (coeff w .fst) (sym (W.weighted (slots n) xs hs))
    ∙ Paths.Map.natural (coeff w) n xs hs (W.factors (slots n))
    ∙ cong (Paths.Boolean.F.paths n xs hs) (funExt (monomial-word w)) ∙ Paths.Boolean.coefficient w xs hs
