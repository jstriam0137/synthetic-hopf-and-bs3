{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ActualOperationBarChains where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (true)
import Cubical.Data.List as L
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupEquiv→GroupHom; compGroupHom; GroupHom≡; idGroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.CosimplicialDifferential as Add
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as A
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as W
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Global
import HopfInvariantOne.Geometry.ActualOperationWordBoundary as Co

private
  line : ∀ ss → A.Input ss → AbGroupHom Scalars (A.Bar ss)
  line L.[] _ = idGroupHom
  line (s L.∷ ss) (x , xs) = compGroupHom (line ss xs)
    ((x ⊗_) , makeIsGroupHom (⊗DistR+⊗ {AGr = A.Slot.R.H s} {BGr = A.Bar ss} x))
  unit : ∀ ss xs → line ss xs .fst true ≡ A.pure ss xs
  unit L.[] xs = refl
  unit (s L.∷ ss) (x , xs) = cong (x ⊗_) (unit ss xs)

module At (range : Global.Cutoffs) (n d : ℕ) where
  module O = Co.In range using (actual; axes)
  module B = Co.In.Step range n d using (module A; module B; module J; module Face; source; target; face; differential)
  module Source = B.B
  module Target = B.A
  module Face (i : F.Fin n) (p : B.J.Profile) where
    module C = B.Face i p using (q; ss; output; on-words)
    module S = Words.FreeWords C.ss
    input : Words.Labels C.ss → A.Input (Target.lists C.q)
    input label = W.input (Target.lists C.q) (O.actual n (C.q .fst)
      (Co.compose i (p .fst) (O.axes (suc n) (p .fst) label)))
    basis : Words.Labels C.ss → AbGroupHom Scalars Target.Bar
    basis label = compGroupHom (line (Target.lists C.q) (input label)) (Target.Sum.basis C.q)
    extend = UP.⊕HIT→H-hom (Words.Labels C.ss) S.Carrier S.structure Target.Bar basis
    local : AbGroupHom (A.Bar C.ss) Target.Bar
    local = compGroupHom (GroupEquiv→GroupHom (Words.chart C.ss)) extend
    on-words : ∀ label → local .fst (Words.axis C.ss label) ≡ C.output label
    on-words label = cong (extend .fst) (Words.computes C.ss label) ∙ cong (Target.Sum.basis C.q .fst) (unit (Target.lists C.q) (input label))
  face : F.Fin n → AbGroupHom Source.Bar Target.Bar
  face i = UP.⊕HIT→H-hom B.J.Profile Source.Sum.Carrier Source.Sum.structure Target.Bar (Face.local i)
  boundary : AbGroupHom Source.Bar Target.Bar
  boundary = Add.HomFamily.sumHom Source.Bar Target.Bar n face
  adjoint-face : ∀ i f → B.face i .fst f ≡ compGroupHom (face i) f
  adjoint-face i f = Words.Total.Into.separates range (suc n) d Scalars (B.face i .fst f) (compGroupHom (face i) f)
    (λ p label → B.Face.on-words i p f label ∙ sym (cong (f .fst) (Face.on-words i p label)))
  adjoint : ∀ f → B.differential .fst f ≡ compGroupHom boundary f
  adjoint f = GroupHom≡ (funExt λ z → Add.HomSummation.preserves-sum (evaluation z) n (λ i → B.face i .fst f)
    ∙ Add.Summation.sum-cong Scalars n (λ i → B.face i .fst f .fst z) (λ i → f .fst (face i .fst z)) (λ i → cong (λ h → h .fst z) (adjoint-face i f))
    ∙ sym (Add.HomSummation.preserves-sum f n (λ i → face i .fst z)))
    where
    evaluation : Source.Bar .fst → AbGroupHom B.target Scalars
    evaluation z = (λ h → h .fst z) , makeIsGroupHom (λ _ _ → refl)
