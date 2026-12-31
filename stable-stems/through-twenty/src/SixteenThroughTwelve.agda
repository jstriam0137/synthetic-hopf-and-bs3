{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenThroughTwelve where

-- The only input is the stable chart. All equivalences constructed
-- from it are actual maps. On S¹⁴ the C₂₄ coordinate is H₁₄.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module SixteenLowerProjection where
  -- When H is the second coordinate on Y, exactness identifies the
  -- previous group with the first coordinate as soon as E is injective.
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Sigma using (≡-×)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open IsGroupHom

  module At {X Y A B : Group₀} (E : GroupHom X Y) (H : GroupHom Y B)
      (mono : isInjective E)
      (zero : (x : fst X) → isInKer H (fst E x))
      (lifts : (y : fst Y) → isInKer H y → isInIm E y)
      (chart : GroupEquiv Y (DirProd A B))
      (reads : (y : fst Y) → snd (fst (fst chart) y) ≡ fst H y) where
    private
      module G = GroupStr (snd B)
      r = fst (fst chart)
      f : GroupHom X A
      fst f x = fst (r (fst E x))
      snd f = makeIsGroupHom λ x y → cong fst (pres· (snd (compGroupHom E (GroupEquiv→GroupHom chart))) x y)

      abstract
        injective : isInjective f
        injective x t = mono x (sym (retEq (fst chart) (fst E x)) ∙ cong (invEq (fst chart))
          (≡-× t (reads _ ∙ zero x) ∙ sym (pres1 (snd chart))) ∙ retEq (fst chart) _)

        onto : isSurjective f
        onto z = let y = invEq (fst chart) (z , G.1g)
                     p = secEq (fst chart) (z , G.1g)
          in T.map (λ { (v , q) → v , cong fst (cong r q ∙ p) }) (lifts y (sym (reads y) ∙ cong snd p))

    equiv : GroupEquiv X A
    equiv = BijectionIsoToGroupEquiv (bijIso f injective onto)

private module SixteenRimChart where
  open import Cubical.Data.Sigma using (_×_)
  import Cubical.HITs.PropositionalTruncation as T

  private module PlaneThroughParity where
    -- A group mapping onto both a plane and a group H may coincide with
    -- their pullback over a common parity. This gives a chart H × C₂ with
    -- the first coordinate prescribed, without choosing any lifts.
    import Cubical.Data.Nat
    import Cubical.Data.Empty
    open import Cubical.Data.Sum as Sum using (_⊎_; isProp⊎)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.DirProd using (DirProd)
    open import PlaneComplement using (Plane; Bit; one; both)
    import PlaneComplement as PC
    import ParityAndQuotient
    import JamesDifferential
    open IsGroupHom

    module At {Y H B : Group₀} (s : GroupHom Y Plane) (p : GroupHom Y H) (t : GroupHom H B)
        (b : fst B) (live : ¬ (b ≡ GroupStr.1g (snd B)))
        (cases : (x : fst H) → isInKer t x ⊎ (fst t x ≡ b))
        (point : Σ[ x ∈ fst H ] fst t x ≡ b)
        (onto : isSurjective s) (cover : isSurjective p)
        (low : (x : fst Y) → isInKer s x → isInKer p x → x ≡ GroupStr.1g (snd Y))
        (zero : (x : fst Y) → isInKer s x → isInKer t (fst p x))
        (high : (x : fst H) → isInKer t x → T.∥ Σ[ v ∈ fst Y ] isInKer s v × (fst p v ≡ x) ∥₁) where
      private
        module A = GroupStr (snd Y)
        module V = GroupStr (snd H)
        module P = GroupStr (snd Plane)
        module C = GroupStr (snd Bit)
        module D = GroupStr (snd B)
        module L = JamesDifferential.Along.Onto s (compGroupHom p t) zero onto using (hom; triangle)
      d = L.hom
      private
        abstract
          nonzero : ¬ ((v : fst Plane) → isInKer d v)
          nonzero k = T.rec Cubical.Data.Empty.isProp⊥ (λ { (v , q) → live
            (sym (snd point) ∙ cong (fst t) (sym q) ∙ sym (L.triangle v) ∙ k _) }) (cover (fst point))

          split : (v : fst Plane) → isInKer d v ⊎ (fst d v ≡ b)
          split v = T.rec (isProp⊎ (D.is-set _ _) (D.is-set _ _) (λ x y → live (sym y ∙ x)))
            (λ { (x , q) → let z = cong (fst d) (sym q) ∙ L.triangle x in
              Sum.map (z ∙_) (z ∙_) (cases (fst p x)) }) (onto v)

        module M = PC.At d b live nonzero split using (module Data; result)
        open M.Data M.result using (coord; correct)
        h = compGroupHom s coord
        z = fst (correct P.1g)

        abstract
          detect : (x : fst Y) → isInKer p x → isInKer h x → x ≡ A.1g
          detect x a c = low x (M.Data.detect M.result _ (L.triangle x ∙ cong (fst t) a ∙ pres1 (snd t)) c) a

          adjust : (x : fst Y) → fst s x ≡ z → isInKer t (fst p x)
          adjust x q = sym (L.triangle x) ∙ cong (fst d) q ∙ fst (snd (correct P.1g)) ∙ pres1 (snd d)

          hit : T.∥ Σ[ x ∈ fst Y ] isInKer p x × (¬ isInKer h x) ∥₁
          hit = T.rec T.squash₁ (λ { (x , q) → T.map (λ { (v , a , r) → x A.· A.inv v ,
            pres· (snd p) x (A.inv v) ∙ cong₂ V._·_ (sym r) (presinv (snd p) v) ∙ V.·InvR _ ,
            λ k → Cubical.Data.Nat.snotz (cong fst (sym (pres· (snd h) x (A.inv v)
              ∙ cong₂ C._·_ (cong (fst coord) q ∙ snd (snd (correct P.1g)))
                (presinv (snd h) v ∙ cong C.inv (cong (fst coord) a ∙ pres1 (snd coord)))) ∙ k)) })
            (high (fst p x) (adjust x q)) }) (onto z)
        module R = ParityAndQuotient.At p h one both cover detect hit using (equiv)

      equiv : GroupEquiv Y (DirProd Bit H)
      equiv = R.equiv

      abstract
        reads : (x : fst Y) → snd (fst (fst equiv) x) ≡ fst p x
        reads x = refl

  open import Cubical.Homotopy.Group.Base using (1π')
  open import StableStems.Third using (third-stem)
  open import SixteenRimDouble using (A₁₄; H₁₄; E₁₄; module J; module C)
  open import SixteenRimCorrection
  open import SixteenRimLift using (Live)
  open import SixteenUpperParity using (Stable; from-fourteen)
  open import FifteenUpperKernel using () renaming (E₁₄ to E₁₄′)
  open import PlaneComplement using (Plane; Bit)
  open import ThreeByThree using (send)
  import SixteenUpperParity
  import SixteenRimColumn
  import Cubical.Foundations.Equiv
  import SeventeenSection
  import OmegaFourteen

  open IsGroupHom

  module At (w₁₅ : Live) (inj : isInjective E₁₄′) (plane : GroupEquiv Stable Plane) where
    module A = SixteenUpperParity.At w₁₅ using (kernel; onward)
    module B = SixteenRimColumn.At inj using (all; joint)
    s = compGroupHom from-fourteen (GroupEquiv→GroupHom plane)
    private
      abstract
        onto : isSurjective s
        onto = compSurjective from-fourteen _ A.onward (λ y →
          T.∣ Cubical.Foundations.Equiv.invEq (fst plane) y , Cubical.Foundations.Equiv.secEq (fst plane) y ∣₁)

        kernel : (x : fst A₁₄) → isInKer s x → isInKer E₁₄ x
        kernel x k = A.kernel x (sym (Cubical.Foundations.Equiv.retEq (fst plane) _)
          ∙ cong (Cubical.Foundations.Equiv.invEq (fst plane)) (k ∙ sym (pres1 (snd plane)))
          ∙ Cubical.Foundations.Equiv.retEq (fst plane) _)

        low : (x : fst A₁₄) → isInKer s x → isInKer H₁₄ x → x ≡ 1π' 30
        low x k = B.joint x (kernel x k)

        zero : (x : fst A₁₄) → isInKer s x → isInKer t (fst H₁₄ x)
        zero x k = send {n = 12} H₁₄ x (B.all x (kernel x k))

        correction : (x : fst J.Z) → isInKer t x → T.∥ Σ[ v ∈ fst A₁₄ ] isInKer s v × (fst H₁₄ v ≡ x) ∥₁
        correction x p = T.map (λ { (v , q , r) → v ,
          cong (fst (compGroupHom SeventeenSection.from-fifteen (GroupEquiv→GroupHom plane))) q
            ∙ pres1 (snd (compGroupHom SeventeenSection.from-fifteen (GroupEquiv→GroupHom plane))) , r }) (high x p)

    module P = PlaneThroughParity.At s H₁₄ t b live cases (C.generator , refl)
      onto OmegaFourteen.onto low zero correction using (d; equiv; reads)
    open P public using (equiv; reads; d)

open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StableStems.Third using (third-stem)
open import StableSecond using (second-stem)
open import PlaneComplement using (Bit; Plane)
open import SixteenUpperParity using (A₁₅; A₁₇; from-fourteen)
open import SixteenLowerPassage using (A₁₂; A₁₃; E₁₃; step; injective)
open import SixteenRimDouble using (H₁₄; A₁₄; module J)

import SixteenUpperParity
import FifteenSquareLive
import FifteenUpperClosed

module Passage = SixteenUpperParity.At FifteenSquareLive.nonzero
  using (module Lower; module Upper; kernel; onward; parity)
open Passage public using (onward; kernel; parity)

module Given (stable : GroupEquiv Plane (Stem.G 16 0)) where
  module Middle = SixteenRimChart.At FifteenSquareLive.nonzero FifteenUpperClosed.mono (invGroupEquiv stable)
  module Low = SixteenLowerProjection.At E₁₃ H₁₄ injective J.suspends J.exact Middle.equiv Middle.reads
    using (equiv)

  twenty-eight-twelve : GroupEquiv Bit A₁₂
  twenty-eight-twelve = invGroupEquiv (compGroupEquiv step Low.equiv)

  twenty-nine-thirteen : GroupEquiv Bit A₁₃
  twenty-nine-thirteen = invGroupEquiv Low.equiv

  thirty-fourteen : GroupEquiv (DirProd Bit (ℤGroup/ 24)) A₁₄
  thirty-fourteen = compGroupEquiv (GroupEquivDirProd idGroupEquiv (third-stem 20)) (invGroupEquiv Middle.equiv)

  thirty-one-fifteen : GroupEquiv (DirProd Bit Plane) A₁₅
  thirty-one-fifteen = compGroupEquiv (GroupEquivDirProd (second-stem 23) stable)
    (invGroupEquiv Passage.Lower.equiv)

  thirty-three-seventeen : GroupEquiv (DirProd Bit Plane) A₁₇
  thirty-three-seventeen = compGroupEquiv (GroupEquivDirProd (first 26) stable)
    (invGroupEquiv Passage.Upper.equiv)
