{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ActualOperationWordBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom; GroupHom≡)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.MayTensorWeight as Sum
import HopfInvariantOne.Algebra.CosimplicialDifferential as Add
import HopfInvariantOne.Algebra.MilnorPositiveDegreePartition as Partition
import HopfInvariantOne.Algebra.LinearScalarRead as Scalar
import HopfInvariantOne.Algebra.ScalarBasisRead as Interpolate
import HopfInvariantOne.Algebra.DirectSumFunctionalExtension as Extension
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Word
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Global

private
  degree-append : ∀ a b → W.degree (a L.++ b) ≡ W.degree a + W.degree b
  degree-append L.[] b = refl
  degree-append (h L.∷ a) b = cong (h +_) (degree-append a b) ∙ +-assoc h (W.degree a) (W.degree b)
Profile : ℕ → Type₀
Profile n = F.Fin n → ℕ
Tuple : (n : ℕ) → Profile n → Type₀
Tuple n q = (i : F.Fin n) → Σ[ w ∈ L.List ℕ ] W.degree w ≡ suc (q i)
shift : ∀ {n : ℕ} → F.Fin n → Profile (suc n) → Profile n
shift F.zero q F.zero = q F.zero + suc (q F.one)
shift F.zero q (F.suc i) = q (F.suc (F.suc i))
shift (F.suc j) q F.zero = q F.zero
shift (F.suc j) q (F.suc i) = shift j (λ k → q (F.suc k)) i
weight : ∀ {n : ℕ} (i : F.Fin n) (q : Profile (suc n)) → Sum.sumFin n (λ j → suc (shift i q j)) ≡ Sum.sumFin (suc n) (λ j → suc (q j))
weight {suc n} F.zero q = sym (+-assoc (suc (q F.zero)) (suc (q F.one)) (Sum.sumFin n (λ j → suc (q (F.suc (F.suc j))))))
weight (F.suc i) q = cong (suc (q F.zero) +_) (weight i (λ j → q (F.suc j)))
compose : ∀ {n : ℕ} (i : F.Fin n) (q : Profile (suc n)) → Tuple (suc n) q → Tuple n (shift i q)
compose F.zero q w F.zero = (w F.zero .fst L.++ w F.one .fst) , degree-append (w F.zero .fst) (w F.one .fst) ∙ cong₂ _+_ (w F.zero .snd) (w F.one .snd)
compose F.zero q w (F.suc j) = w (F.suc (F.suc j))
compose (F.suc i) q w F.zero = w F.zero
compose (F.suc i) q w (F.suc j) = compose i (λ k → q (F.suc k)) (λ k → w (F.suc k)) j

module In (range : Global.Cutoffs) where
  module G = Global.In range using (slots; module At)
  actual : (n : ℕ) (q : Profile n) → Tuple n q → Word.Words (G.slots n q)
  actual zero q w = tt
  actual (suc n) q w = w F.zero , actual n (λ i → q (F.suc i)) (λ i → w (F.suc i))
  axes : (n : ℕ) (q : Profile n) → Basis.Labels (G.slots n q) → Tuple n q
  axes (suc n) q (u , v) F.zero = u .fst , u .snd .snd
  axes (suc n) q (u , v) (F.suc i) = axes n (λ k → q (F.suc k)) v i
  module Step (n d : ℕ) where
    module A = G.At n d using (Bar; module Sum; lists)
    module B = G.At (suc n) d using (Bar; module Sum; lists)
    module I = Partition.At n d using (Profile)
    module J = Partition.At (suc n) d using (Profile)
    source = HomAbGroup A.Bar Scalars
    target = HomAbGroup B.Bar Scalars
    module Face (i : F.Fin n) (p : J.Profile) where
      q : I.Profile
      q = shift i (p .fst) , (weight i (p .fst) ∙ p .snd)
      ss = B.lists p
      output : Basis.Labels ss → A.Bar .fst
      output label = A.Sum.basis q .fst (Bar.pure (A.lists q) (Word.input (A.lists q) (actual n (q .fst) (compose i (p .fst) (axes (suc n) (p .fst) label)))))
      test : Basis.Labels ss → AbGroupHom source Scalars
      test label .fst f = f .fst (output label)
      test label .snd = makeIsGroupHom λ _ _ → refl
      local : AbGroupHom source (HomAbGroup (Bar.Bar ss) Scalars)
      local .fst f = compGroupHom (GroupEquiv→GroupHom (Basis.chart ss)) (Interpolate.Construction.read (Basis.Labels ss) (λ i → test i .fst f))
      local .snd = makeIsGroupHom λ f g → GroupHom≡ (funExt λ z → IsGroupHom.pres·
        (Scalar.At.transpose (Basis.Labels ss) {G = source} test (Basis.chart ss .fst .fst z) .snd) f g)
      on-words : ∀ f label → local .fst f .fst (Basis.axis ss label) ≡ f .fst (output label)
      on-words f label = cong (Interpolate.Construction.read (Basis.Labels ss) (λ i → test i .fst f) .fst) (Basis.computes ss label)
        ∙ Interpolate.Construction.on-basis (Basis.Labels ss) (λ i → test i .fst f) label
    face : F.Fin n → AbGroupHom source target
    face i = Extension.At.extension J.Profile (λ p → Bar.Bar (B.lists p)) source Scalars (Face.local i)
    differential : AbGroupHom source target
    differential = Add.HomFamily.sumHom source target n face
