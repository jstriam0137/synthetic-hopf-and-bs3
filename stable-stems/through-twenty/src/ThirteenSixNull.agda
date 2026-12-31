{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenSixNull where

-- Choose a component of a nullhomotopy after ten suspensions
-- for a map representing a triple in π₁₉(S⁶). The nonzero case
-- uses νσν, with the ambiguity of σν killed on the left by ν.

open import Cubical.Foundations.Prelude
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T

private module FixedLongWord where
  -- A product with vanishing right factor after suspension admits
  -- a specified higher null component if postcomposition kills the
  -- remaining tracks. It extends to any representative of the class
  -- when the source ambiguity dies under the same suspensions.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel; rCancel; assoc; symDistr; cong-∙)
  open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
  open import Cubical.Data.Nat.Base using (ℕ; suc) renaming (zero to zeroℕ)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙; suspFun; suspFunConst)
  open ST using (∣_∣₂; ∥_∥₂)

  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import Cubical.Data.Sum.Base as Sum using (_⊎_)
  open import NullComponents using (Null)
  open import SuspendedCofiber using (module Adjunction)
  open Adjunction using (up; up∙; up∙-composition)
  open import SuspensionComposition using (iterate; raise)
  open import JoinInterchange using (normalize-many)
  import IndexedSuspensions as I
  import TrackReadout
  import SuspendedTrackKernel
  import StableTrackComparison as Tracks

  module At (a : S₊∙ 9 →∙ S₊∙ 6) (g : S₊∙ 19 →∙ S₊∙ 9)
    (inner : ∣ up∙ 10 g ∣₂ ≡ 1π' 29)
    (post : (x : π' 30 (S₊∙ 19)) → isInKer (π'∘∙Hom 29 (raise 8 5 10 a)) x)
    (low : (x : π' 20 (S₊∙ 6)) → isInKer (iterate 19 5 10) x) where
    private
      module K = SuspendedTrackKernel.Post.At 28 (raise 8 5 10 a) post
      module S = Tracks.On 18 5 5 (idfun∙ (S₊∙ 16))
      abstract
        killed : S.Condition
        killed x = TrackReadout.At.ident 18 5 10 (fst (S.A.raise 10) x)
          ∙ I.Classes.unpack 29 15 _ _ (TrackReadout.At.read 18 5 10 x)
          ∙ low x
        standard : ∥ Null (up∙ 10 (a ∘∙ g)) ∥₂
        standard = ST.map (λ r → up∙-composition 10 a g
          ∙ cong (_∘∙ up∙ 10 g) (normalize-many 8 5 10 a) ∙ r)
          (K.transport-null inner (snd (post∘∙ (S₊∙ 29) (raise 8 5 10 a))))

        unit : (k : ℕ) {X Y : Pointed₀} → up∙ k (const∙ X Y) ≡ const∙ _ _
        unit zeroℕ = refl
        unit (suc k) {X} {Y} = cong (up∙ 1) (unit k {X} {Y}) ∙ (λ i → suspFunConst (pt (up k Y)) i , refl)

        change : (u v : S₊∙ 19 →∙ S₊∙ 6) → ∣ u ∣₂ ≡ ∣ v ∣₂ →
          ∥ Null (up∙ 10 v) ∥₂ → ∥ Null (up∙ 10 u) ∥₂
        change u v e r = T.rec→Set ST.squash₂
          (λ p → along ∣ cong S.act p ∣₂) (λ p q → cong along (S.Given.same killed p q))
          (Iso.fun ST.PathIdTrunc₀Iso e)
          where
          along : ∥ S.act u ≡ S.act v ∥₂ → ∥ Null (up∙ 10 u) ∥₂
          along p = ST.rec2 ST.squash₂ (λ x y → ∣ sym (∘∙-idʳ (up∙ 10 u)) ∙ x
            ∙ ∘∙-idʳ (up∙ 10 v) ∙ y ∣₂) p r

    abstract
      choose : (u : S₊∙ 19 →∙ S₊∙ 6) → ((∣ u ∣₂ ≡ 1π' 19) ⊎ (∣ u ∣₂ ≡ ∣ a ∘∙ g ∣₂)) → ∥ Null (up∙ 10 u) ∥₂
      choose u (Sum.inl p) = change u (const∙ _ _) p ∣ unit 10 {S₊∙ 19} {S₊∙ 6} ∣₂
      choose u (Sum.inr p) = change u (a ∘∙ g) p standard

private module NuElevenAnnihilation where
  -- Every stable class in stem eleven lifts to S⁵. Its product by ν
  -- therefore comes from π₂₀(S⁶), whose stable image vanishes.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInKer; isSurjective)
  open import StableStems.Range using (module Stem)
  open import LowProducts using (ν)
  open import SuspensionComposition using (iterate; module Post)
  open import SuspensionThrough using (split)
  import IndexedSuspensions as I
  import ElevenStability
  import SixLowStableZero

  up = iterate 19 8 10
  post = π'∘∙Hom 29 (ν 11)
  private
    e = Stem.stabilize 11 6
    abstract
      onto : isSurjective up
      onto x = T.map (λ { (v , t) → fst (iterate 15 4 4) v ,
        I.Classes.unpack 29 18 (fst up (fst (iterate 15 4 4) v))
          (fst (fst e) (fst ElevenStability.stabilize v))
          (sym (split 15 4 4 10 v) ∙ split 15 4 8 6 v
            ∙ sym (I.through 11 0 6 (fst ElevenStability.stabilize v)))
          ∙ cong (fst (fst e)) t ∙ secEq (fst e) x })
        (ElevenStability.onto (invEq (fst e) x))

  abstract
    vanish : (x : fst (Stem.G 11 6)) → isInKer post x
    vanish x = T.rec (ST.squash₂ _ _) (λ { (y , p) →
      cong (fst post) (sym p) ∙ sym (Post.natural 19 8 5 (ν 1) 10 y)
        ∙ SixLowStableZero.step-ten (fst (π'∘∙Hom 19 (ν 1)) y) }) (onto x)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc) renaming (zero to zeroℕ)
open import Cubical.Data.Sigma using (≃-×; _×_)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import SuspendedCofiber using (module Adjunction)
open Adjunction using (up∙; up∙-composition; up)
open import LowProducts using (ν; η)
open import SuspensionComposition using (iterate; raise; module Post)
open import JoinInterchange using (normalize-many)
open ST using (∣_∣₂)
open IsGroupHom
open import StableStems.SeventhRange using () renaming (projection to σ)
open import NullComponents using (Null)
open import SuspendedCofiber using (module Adjunction)
open import SuspensionThrough using (split)
import IndexedSuspensions as I

import TrackReadout
import MarkedNullHopf
import NullHopf
import SixLowStableZero
import ThirteenSixImage as Image
open ST using (∥_∥₂)

private
  g = σ 0 ∘∙ ν 11
  abstract
    inner : ∣ up∙ 10 g ∣₂ ≡ 1π' 29
    inner = sym (SuspensionComposition.Along.computes 18 8 10 g)
      ∙ I.Classes.unpack 28 18 _ _ (split 18 8 3 7 ∣ g ∣₂)
      ∙ cong (fst (iterate 21 11 7)) (cong (fst (iterate 18 8 3))
        (sym NullHopf.at-nine) ∙ NullHopf.stable ∙ MarkedNullHopf.full)
      ∙ pres1 (snd (iterate 21 11 7))

  module L = FixedLongWord.At (ν 1) g inner NuElevenAnnihilation.vanish SixLowStableZero.step-ten

abstract
  choose : (u : S₊∙ 19 →∙ S₊∙ 6) → Image.Form ∣ u ∣₂ → ∥ Null (up∙ 10 u) ∥₂
  choose = L.choose
