{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenSelectedSection where

-- Normalize the lift by H₆ and E₆ simultaneously. The Toda bracket
-- produces a binary primitive value and its suspension must be the
-- unique nonzero σ′-multiple obtained by precomposition with E⁴(η²σ).
-- No nullhomotopy or representative of a James map has to be chosen.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module CyclicBinaryValue where
  -- A homomorphism from a cyclic group to a group of exponent two
  -- has at most one nonzero value. Every generator realizes that value.
  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Nat using (ℕ; zero; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ThreeByThree using (Period)

  module At {G D : Group₀} (n : ℕ) (e : GroupEquiv (ℤGroup/ suc n) G)
      (f : GroupHom G D) (exp : (z : fst D) → Period 2 D z) where
    private
      module A = Chart n G e
      module B = GroupStr (snd D)
      v = fst f A.generator
      abstract
        binary : (i : ℕ) → (pos i ℤ[ D ]· v ≡ B.1g) ⊎ (pos i ℤ[ D ]· v ≡ v)
        binary zero = inl refl
        binary (suc i) with binary i
        ... | inl t = inr (cong (v B.·_) t ∙ B.·IdR _)
        ... | inr t = inl (cong (v B.·_) (t ∙ sym (B.·IdR v)) ∙ exp v)

        opposite : (z : fst D) → B.inv z ≡ z
        opposite z = sym (GroupTheory.invUniqueR D (cong (z B.·_) (sym (B.·IdR z)) ∙ exp z))

    abstract
      identify : (z : fst D) → ¬ (z ≡ B.1g) → isInIm f z → z ≡ v
      identify z nz = T.rec (B.is-set _ _) λ { (x , q) → step x
        (sym q ∙ cong (fst f) (sym (A.generates x))
          ∙ homPresℤ· f A.generator (pos (fst (invEq (fst e) x)))) }
        where
        step : (x : fst G) → z ≡ pos (fst (invEq (fst e) x)) ℤ[ D ]· v → z ≡ v
        step x q with binary (fst (invEq (fst e) x))
        ... | inl a = Empty.rec (nz (q ∙ a))
        ... | inr b = q ∙ b

      identify-inverse : (z : fst D) → ¬ (z ≡ B.1g) → isInIm f (B.inv z) → z ≡ v
      identify-inverse z nz q = identify z nz (subst (isInIm f) (opposite z) q)

private module ExactCoordinates where
  -- A secondary homomorphism separating the image of i gives a
  -- uniqueness principle for lifts through the following map f.
  open import Cubical.Foundations.HLevels using (isProp×)
  open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.MorphismProperties using
    (makeIsGroupHom; compGroupHom; isInjective→isMono)
  open IsGroupHom

  module At {A G Y D : Group₀} (i : GroupHom A G) (f : GroupHom G Y)
      (g : GroupHom G D) (exact : (x : fst G) → isInKer f x → isInIm i x)
      (mono : isInjective (compGroupHom i g)) where
    private
      pair : GroupHom G (DirProd Y D)
      fst pair x = fst f x , fst g x
      snd pair = makeIsGroupHom λ x y → ≡-× (pres· (snd f) x y) (pres· (snd g) x y)
      abstract
        injective : isInjective pair
        injective x t = T.rec (GroupStr.is-set (snd G) _ _) (λ { (v , q) → sym q
          ∙ cong (fst i) (mono v (cong (fst g) q ∙ cong snd t)) ∙ pres1 (snd i) })
          (exact x (cong fst t))

    Fibre : fst Y → fst D → Type₀
    Fibre y d = Σ[ x ∈ fst G ] (fst f x ≡ y) × (fst g x ≡ d)

    abstract
      joint : (x z : fst G) → fst f x ≡ fst f z → fst g x ≡ fst g z → x ≡ z
      joint x z p q = isInjective→isMono pair injective {x} {z} (≡-× p q)

      unique : (y : fst Y) (d : fst D) → isProp (Fibre y d)
      unique y d (x , p , q) (z , s , t) = Σ≡Prop (λ _ →
        isProp× (GroupStr.is-set (snd Y) _ _) (GroupStr.is-set (snd D) _ _))
        (joint x z (p ∙ sym s) (q ∙ sym t))

      choose : (y : fst Y) (d : fst D) → T.∥ Fibre y d ∥₁ → Fibre y d
      choose y d = T.rec (unique y d) (λ w → w)

open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.MorphismProperties using
  (isSetGroupHom; compGroupEquiv; GroupEquivDirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period)
open import ChosenCharts using (C; _⊕_; K; module All)
open import RimProjection using (complete)
open import UnstableClient using (fourteen-seven)
open import SevenLiftClass using (σ′)
open import SixHopfParity using (I₁₁; id₁₁; module L)
open import SixteenSixExact using (A₅; A₆; Y; E₅; H; module On)
open import SixteenSixDouble using (E₆)
open import SixteenSixExponent using (A₇; c)
open import SixteenEntrance using (module Five)
open import SixteenLowCharts using (twenty-one-five)
open import SixteenFifthMono using (injective)
open import SixteenFromFive using (exponent; recover)
open import SixteenZetaRelation using (E³; pre; factor; killed-pre)
open import SevenEvenComposite using (E²)
import SixRestriction as R
import SixJames
import SixteenSixDouble as D
import SixteenZetaLift as Z
import SixthSuspendedFamily as F
import SelectedJamesPairs

import CyclicKernelSection

import ExactSectionImage
import BinarySuspensionImage
import CyclicOrder504
open S using (∣_∣₂)

private
  module James = SelectedJamesPairs.At.With 3 R.encode R.one R.u R.letter
  module Chosen = James.Value isSetGroupHom (λ h _ → H h)
  module Bit = CyclicBinaryValue.At 119 fourteen-seven pre exponent
  e = All.twenty-two-eleven complete
  module Base = Chart 503 Y e

H₆ : GroupHom A₆ Y
H₆ = Chosen.value

ζ₁₁ : fst Y
ζ₁₁ = Base.generator

σ′η²σ : fst A₇
σ′η²σ = fst pre σ′

private
  abstract
    exact : (x : fst A₆) → isInKer H₆ x → isInIm E₅ x
    exact x r = T.rec T.squash₁ (λ { (h , p , q) → On.exact h p x
      (sym (cong (λ f → fst f x) q) ∙ r) }) Chosen.possible

    kill : (a : fst A₅) → isInKer H₆ (fst E₅ a)
    kill a = T.rec (S.squash₂ _ _) (λ { (h , p , q) → cong (λ f → fst f (fst E₅ a)) q
      ∙ On.annihilate h p a }) Chosen.possible

    even : (x : fst A₆) → isInKer E₆ x → Period 252 Y (fst H₆ x)
    even x z = T.rec (S.squash₂ _ _) (λ { (h , p , q) → cong (λ f → pos 252 ℤ[ Y ]· fst f x) q
      ∙ F.At.On.even Five.exponent h p x z }) Chosen.possible

  module Detect = ExactCoordinates.At E₅ H₆ E₆ exact (recover injective)
  Witness = Detect.Fibre ζ₁₁ σ′η²σ

  module For (h : SixJames.James) (p : SixJames.Agreement h)
      (r : H₆ ≡ H h) (w : S₊∙ 11 →∙ S₊∙ 6)
      (q : fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· id₁₁) where
    module V = D.On.With h p w q
    module M = CyclicKernelSection.At (π'-comm 20 {A = S₊∙ 11}) 251 e (H h) E₆ V.s V.full V.killed

    abstract
      obtain : Witness
      obtain = T.rec (Detect.unique ζ₁₁ σ′η²σ) (λ { (x , m , d) →
        let value = Bit.identify-inverse (fst E₆ x)
              (λ z → d (F.At.On.even Five.exponent h p x z)) (factor w x m)
            y , a , b = M.normalize x value d
        in y , cong (λ f → fst f y) r ∙ a , b }) (Z.With.lift-odd h w q)

  abstract
    chosen : Witness
    chosen = T.rec (Detect.unique ζ₁₁ σ′η²σ) (λ { (h , p , r) →
      T.rec (Detect.unique ζ₁₁ σ′η²σ) (λ { (w , q) → For.obtain h p r w q })
        (D.On.exists h p) }) Chosen.possible

ζ′ : fst A₆
ζ′ = fst chosen

abstract
  hopf : fst H₆ ζ′ ≡ ζ₁₁
  hopf = fst (snd chosen)

  suspension : fst E₆ ζ′ ≡ σ′η²σ
  suspension = snd (snd chosen)

  unique : (x : fst A₆) → fst H₆ x ≡ ζ₁₁ → fst E₆ x ≡ σ′η²σ → x ≡ ζ′
  unique x a b = Detect.joint _ _ (a ∙ sym hopf) (b ∙ sym suspension)

  dies : isInKer E³ ζ′
  dies = cong (fst E²) suspension ∙ killed-pre σ′

private
  module S₆ = CyclicKernelSection.Section 502 e H₆ ζ′ hopf (SixteenEntrance.exponent ζ′)
  module A = ExactSectionImage.At c E₅ H₆ exact kill E³ S₆.section S₆.lifts (S₆.annihilated E³ dies)
  module X = A.Mono injective
  module B = BinarySuspensionImage.At (π'-comm 21 {A = S₊∙ 7}) 251 e E₅ H₆ exact kill
    S₆.section S₆.lifts E₆ (λ x → exponent (fst E₆ x))
  module Check = B.Detect (CyclicOrder504.At.full e) even

twenty-two-six : GroupEquiv (C 504 ⊕ K) A₆
twenty-two-six = compGroupEquiv (GroupEquivDirProd e twenty-one-five) X.chart

abstract
  at-one : fst (fst twenty-two-six) ((1 , tt) , (0 , tt) , (0 , tt)) ≡ ζ′
  at-one = cong (λ x → fst (fst X.chart) (ζ₁₁ , x)) (IsGroupHom.pres1 (snd twenty-one-five))
    ∙ X.first _ ∙ S₆.chosen

  at-zero : (a : fst K) → fst (fst twenty-two-six) ((0 , tt) , a) ≡ fst E₅ (fst (fst twenty-one-five) a)
  at-zero a = cong (λ x → fst (fst X.chart) (x , fst (fst twenty-one-five) a))
    (IsGroupHom.pres1 (snd e)) ∙ X.second _

open B public using (pair; image; lift) renaming (at-zero to lower-axis)

abstract
  monic : isInjective pair
  monic = Check.injective (recover injective)

  upper : fst pair ((1 , tt) , 1π' 21) ≡ σ′η²σ
  upper = B.one ∙ cong (fst E₆) S₆.chosen ∙ suspension
