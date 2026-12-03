{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BarCoefficientPrefixLinearity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (zero-<suc)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.List as List
open import Cubical.Data.Bool using (true)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; GroupHom≡)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Raw
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.FreeBarInteriorFacePrefix as P

module At (range : G.Cutoffs) (a t n : ℕ) where
  private
    v = suc a + t
    module S = G.In.At range n t using (lists; Bar; module P; module Sum)
    module T = G.In.At range (suc n) v using (Bar; module P; module Sum)
    slot = G.In.slot range a
    module R = Raw.One slot using (module B; axis; admissible)
    module H = Bar.Slot.R slot using (H)
    module E = Basis.Head.F slot using (basis)
    module K = AbGroupStr (H.H .snd)
    module Maps = AbGroupStr (HomAbGroup S.Bar T.Bar .snd)
    singleton : BasisWord (suc a)
    singleton = (suc a List.∷ List.[]) , (zero-<suc , tt , tt) , +-zero (suc a)
  profile : S.P.Profile → T.P.Profile
  profile = P.At.Prefix.In.profile range a singleton n t
  represented : H.H .fst → AbGroupHom S.Bar T.Bar
  represented h = UP.⊕HIT→H-hom S.P.Profile S.Sum.Carrier S.Sum.structure T.Bar (λ q →
    compGroupHom ((h ⊗_) , makeIsGroupHom (⊗DistR+⊗ {AGr = H.H} {BGr = Bar.Bar (S.lists q)} h)) (T.Sum.basis (profile q)))
  private
    linear : (h k : H.H .fst) → represented (K._+_ h k) ≡ Maps._+_ (represented h) (represented k)
    linear h k = GroupHom≡ (funExt (S.Sum.hom-agreement T.Bar (represented (K._+_ h k)) (Maps._+_ (represented h) (represented k)) (λ q z →
      cong (T.Sum.basis (profile q) .fst) (⊗DistL+⊗ {AGr = H.H} {BGr = Bar.Bar (S.lists q)} h k z)
      ∙ IsGroupHom.pres· (T.Sum.basis (profile q) .snd) (h ⊗ z) (k ⊗ z))))
  -- All linear combinations of operation coefficients act on all bar
  -- tails.  This is linearity in both variables, before taking homology.
  coefficients : AbGroupHom (Op.Operations (suc a)) (HomAbGroup S.Bar T.Bar)
  coefficients = compGroupHom (GroupEquiv→GroupHom R.B.equivalence) (represented , makeIsGroupHom linear)
  on-basis : (θ : BasisWord (suc a)) → coefficients .fst (E.basis θ .fst true) ≡ P.At.Prefix.In.prefix range a θ n t
  on-basis θ = cong represented (cong (R.B.equivalence .fst .fst) (sym (Basis.Head.coordinate slot θ)) ∙ secEq (R.B.equivalence .fst) (R.axis (R.admissible θ)))
    ∙ GroupHom≡ (funExt (S.Sum.hom-agreement T.Bar (represented (R.axis (R.admissible θ))) (P.At.Prefix.In.prefix range a θ n t) (λ q z → refl)))
