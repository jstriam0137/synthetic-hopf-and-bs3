{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteGradedFreeLayer where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc; inj-m+; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Algebra.AdemRewriting as Adem
import HopfInvariantOne.Algebra.DirectSumEquivalences as Sum
import HopfInvariantOne.Geometry.ShiftedStableAdmissibleBasis as Coeff
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Resolution
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Algebra
open import Cubical.HITs.Pushout.Base using (cofib∙)

module Shift (a g N t : ℕ) (absolute : a + g ≡ N) where
  Source = Coeff.Label g t
  Target = Coeff.Label N (a + t)
  raise : Source → Target
  raise (w , adm , p) = w , adm , cong (_+ Words.degree w) (sym absolute) ∙ sym (+-assoc a g (Words.degree w)) ∙ cong (a +_) p
  lower : Target → Source
  lower (w , adm , p) = w , adm , inj-m+ {m = a} (+-assoc a g (Words.degree w) ∙ cong (_+ Words.degree w) absolute ∙ p)
  labels : Source ≃ Target
  labels = isoToEquiv (iso raise lower
    (λ w → Σ≡Prop (λ v → isProp× (Words.admissible-prop v) (isSetℕ _ _)) refl)
    (λ w → Σ≡Prop (λ v → isProp× (Words.admissible-prop v) (isSetℕ _ _)) refl))
  module Change = Sum.Reindex Source Target labels Coeff.F₂ using (equivalence)
  coefficient = Change.equivalence

module Homogeneous (g r : ℕ) where
  private
    to : Coeff.Label g (g + r) → Adem.BasisWord r
    to (w , ad , p) = w , ad , inj-m+ {m = g} p
    back : Adem.BasisWord r → Coeff.Label g (g + r)
    back (w , ad , p) = w , ad , cong (g +_) p
    labels = isoToEquiv (iso to back
      (λ w → Σ≡Prop (λ v → isProp× (Words.admissible-prop v) (isSetℕ _ _)) refl)
      (λ w → Σ≡Prop (λ v → isProp× (Words.admissible-prop v) (isSetℕ _ _)) refl))
    module C = Sum.Reindex (Coeff.Label g (g + r)) (Adem.BasisWord r) labels Coeff.F₂ using (equivalence)
  operations : AbGroupEquiv (Coeff.Words.Total g (g + r)) (Algebra.Operations r)
  operations = C.equivalence

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (x : T.Layer h X) (t : ℕ) (ok : t ≤ w) where
    private
      module L = T.Layer x using (L; degree; a; offset; module S)
      module F = Resolution.Window.Row base w room x t ok using (Model; equivalence; on-word; word-vector; word; onto)
    open EMCoordinates L.L using (count; degree)
    module AtSlot (j : Fin count) = Shift L.a (L.offset j) (degree j) t (L.degree j) using (coefficient; raise)
    -- Each coordinate uses its genuine internal offset, including redundant
    -- coordinates and the empty coefficient group below that offset.
    Internal = ΠAbGroup (λ j → Coeff.Words.Total (L.offset j) t)
    layer = cofib∙ (L.S.projection .fst)
    private
      reindex : AbGroupEquiv Internal F.Model
      reindex .fst = equivΠCod (λ j → AtSlot.coefficient j .fst)
      reindex .snd = makeIsGroupHom λ v u → funExt λ j → IsGroupHom.pres· (AtSlot.coefficient j .snd) (v j) (u j)
    chart : AbGroupEquiv Internal (coHomRedGr (L.a + t) ℤ/2 layer)
    chart = compGroupEquiv reindex F.equivalence
    word-vector : (j : Fin count) → Coeff.Label (L.offset j) t → Internal .fst
    word-vector j v = invEq (reindex .fst) (F.word-vector j (AtSlot.raise j v))
    on-word : (j : Fin count) (v : Coeff.Label (L.offset j) t) →
      chart .fst .fst (word-vector j v) ≡ F.word j (AtSlot.raise j v)
    on-word j v = cong (F.equivalence .fst .fst) (secEq (reindex .fst) _) ∙ F.on-word j (AtSlot.raise j v)
    open F public using (onto)
