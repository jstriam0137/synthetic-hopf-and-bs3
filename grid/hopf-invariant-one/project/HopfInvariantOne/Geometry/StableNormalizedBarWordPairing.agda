{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableNormalizedBarWordPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool using (Bool; true; false; _and_)
open import Cubical.Data.Sigma using (_×_; ΣPathP; Σ-syntax)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing using (IsCommRingHom)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as Evaluate
import HopfInvariantOne.Algebra.AdmissibleWords as W
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.MilnorRowConcatenation as Cat
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Raw
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Actual
import HopfInvariantOne.Geometry.StableNormalizedMilnorBarTerms as Terms
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Faces
import HopfInvariantOne.Geometry.StableMilnorBarCupEvaluation as Product
import HopfInvariantOne.Geometry.StableMilnorBarSingleEvaluation as Single
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Stable

module One (s : Actual.Slot) where
  module A = Actual.Slot s
  module B = Stable.InWindow A.k (suc A.d) A.window using (equivalence; on-word)
  module S where
    open Single.At A.k (suc A.d) A.window public using (native; on-word)
    module Test (p : ℕ) = Single.At.Test A.k (suc A.d) A.window p using (blocks)
  module U where
    open Evaluate.Universal (suc A.k) public using (Space; generator; fundamental)
    module C = Evaluate.Universal.C (suc A.k) using (Class; word-degree)
  Word = Σ[ w ∈ L.List ℕ ] W.degree w ≡ suc A.d
  family : ℕ → Type₀
  family = λ t → coHom t ℤ/2 U.Space
  degree : ∀ (w : Word) → U.generator (w .fst) .fst ≡ A.R.t
  degree w = U.C.word-degree (w .fst) (suc A.k , U.fundamental) ∙ cong (suc A.k +_) (w .snd)
  axis : Word → A.R.H .fst
  axis w = subst family (degree w) (U.generator (w .fst) .snd)
  represents : ∀ w → (A.R.t , axis w) ≡ U.generator (w .fst)
  represents w = sym (ΣPathP (degree w , subst-filler family (degree w) (U.generator (w .fst) .snd)))
  admissible : BasisWord (suc A.d) → Word
  admissible (w , good , eq) = w , eq
  value : (i : A.Index) (w : Word) → A.R.M.raw (A.R.label (Iso.fun A.R.Milnor.iso i)) A.R.t .fst (axis w)
    ≡ Faces.At.Read.reader (L.length (w .fst)) (Raw.chron (w .fst)) (S.Test.blocks (L.length (w .fst))) .fst (S.native i)
  value i w = cong (R.read A.R.M.T.U.Space (A.R.M.raw (A.R.label (Iso.fun A.R.Milnor.iso i)))) (represents w) ∙ S.on-word (w .fst) i

Words : L.List Actual.Slot → Type₀
Words L.[] = Unit
Words (s L.∷ ss) = One.Word s × Words ss
input : ∀ ss → Words ss → Actual.Input ss
input L.[] words = tt
input (s L.∷ ss) (w , ws) = One.axis s w , input ss ws
size : ∀ ss → Words ss → ℕ
size L.[] words = 0
size (s L.∷ ss) (w , ws) = L.length (w .fst) + size ss ws
grade : ∀ ss (ws : Words ss) → Vars.Grade (size ss ws)
grade L.[] ws = V.[]
grade (s L.∷ ss) (w , ws) = Raw.chron (w .fst) V.++ grade ss ws
blocks : ∀ ss (ws : Words ss) → Faces.At.Blocks (size ss ws) (L.length ss)
blocks L.[] ws ()
blocks (s L.∷ ss) (w , ws) = Product.At.Product.blocks (L.length (w .fst)) (size ss ws) 1 (L.length ss)
  (One.S.Test.blocks s (L.length (w .fst))) (blocks ss ws)
module Read (ss : L.List Actual.Slot) (ws : Words ss) where
  χ = Faces.At.Read.reader (size ss ws) (grade ss ws) (blocks ss ws)

matching : ∀ ss (ws : Words ss) (r : Terms.Slice.Rows ss) →
  Actual.entry ss (input ss ws) (Terms.tuple ss r) ≡ Read.χ ss ws .fst (Cat.At.polynomial (L.length ss) (Terms.Slice.shape ss r))
matching L.[] ws r = sym (cong (Vars.At.coeff 0 V.[] .fst) (IsCommRingHom.pres1 (Faces.At.Test.hom 0 (blocks L.[] ws) .snd)))
matching (s L.∷ ss) (w , ws) r = cong₂ _and_ (One.value s (r F.zero) w) (matching ss ws (λ i → r (F.suc i)))
  ∙ sym (Product.At.Product.full (L.length (w .fst)) (size ss ws) 1 (L.length ss) (One.S.Test.blocks s (L.length (w .fst))) (blocks ss ws)
    (Raw.chron (w .fst)) (grade ss ws) (One.S.native s (r F.zero)) (Cat.At.polynomial (L.length ss) (Terms.Slice.shape ss (λ j → r (F.suc j)))))
  ∙ cong (Read.χ (s L.∷ ss) (w , ws) .fst) (Cat.More.split (L.length ss) (Terms.Slice.shape (s L.∷ ss) r))

module At (ss : L.List Actual.Slot) where
  module T where
    open Terms.At ss public using (comparison; evaluates)
    module P where
      open Terms.At.P ss public using (basis; monomial; representative)
      module B where
        module Selected = Terms.At.P.B.Selected ss using (Group; inclusion)
        module P = Terms.At.P.B.P ss using (monomial-value)
      module Free = Terms.At.P.Free ss using (basis; hom-agreement)
  on-basis : ∀ ws r →
    T.comparison .fst .fst (T.P.basis .fst .fst (T.P.Free.basis r .fst true)) .fst (Actual.pure ss (input ss ws))
      ≡ Read.χ ss ws .fst (T.P.B.P.monomial-value (T.P.monomial r))
  on-basis ws r = T.evaluates r (input ss ws) ∙ matching ss ws r

  module Evaluation (ws : Words ss) where
    left : AbGroupHom T.P.B.Selected.Group Scalars
    left = compGroupHom (GroupEquiv→GroupHom T.comparison)
      ((λ z → z .fst (Actual.pure ss (input ss ws))) , makeIsGroupHom λ _ _ → refl)
    right : AbGroupHom T.P.B.Selected.Group Scalars
    right = compGroupHom T.P.B.Selected.inclusion (Read.χ ss ws)
    private
      f = compGroupHom (GroupEquiv→GroupHom T.P.basis) left
      g = compGroupHom (GroupEquiv→GroupHom T.P.basis) right
      axes : ∀ r b → f .fst (T.P.Free.basis r .fst b) ≡ g .fst (T.P.Free.basis r .fst b)
      axes r false = IsGroupHom.pres1 (compGroupHom (T.P.Free.basis r) f .snd)
        ∙ sym (IsGroupHom.pres1 (compGroupHom (T.P.Free.basis r) g .snd))
      axes r true = on-basis ws r ∙ sym (cong (Read.χ ss ws .fst) (T.P.representative r))
    agrees : ∀ x → left .fst x ≡ right .fst x
    agrees x = cong (left .fst) (sym (secEq (T.P.basis .fst) x))
      ∙ T.P.Free.hom-agreement Scalars f g axes (invEq (T.P.basis .fst) x)
      ∙ cong (right .fst) (secEq (T.P.basis .fst) x)
