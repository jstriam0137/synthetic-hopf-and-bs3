{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthBounds where

private
  module ConeTop where
    -- The two-cell complex Cη₉ in degree 12 has exponent dividing 24.
    -- The seventh suspension of π₁₂(S⁵) lands in the multiples of eight
    -- in π₁₉(S¹²), so already three times this image composes trivially.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Data.Nat using (snotz)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    import Cubical.Data.Empty as Empty
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemSeven.CircleExponents using (Exponent)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import SuspensionComposition using (iterate)
    open import StableStems.ClassicalLow using (first; first-at-one)
    open import SecondStem using (second-stem; second-stem-at-one)
    open import StableStems.SeventhRange using (seventh-stem)
    open import UnstableClient using (twelve-five)
    open import LowProducts using (η; η·η; module StableRight)
    open import ConeNineDouble using (C; i)
    open import SigmaSwap using (consecutive)
    import ConeNine
    import EnhancedDegrees

    private
      module A = ConeNine.On (η 6)
      M = π'Gr 11 C
      X = π'Gr 18 (S₊∙ 12)
      Y = π'Gr 18 C
      E = iterate 11 4 7
      post = π'∘∙Hom 11 (η 7)
      open IsGroupHom

      abstract
        -- η takes the generator of the first stem to that of the second.
        inject : isInjective post
        inject x =
          let e = fst (first 8)
              f = fst (second-stem 6)
              P = λ y → fst post y ≡ 1π' 12 → y ≡ 1π' 12
              nonzero : fst post (fst e (1 , tt)) ≡ 1π' 12 → Empty.⊥
              nonzero p = snotz (cong fst (sym (retEq f (1 , tt))
                ∙ cong (invEq f) (second-stem-at-one 6 ∙ sym (η·η 6)
                  ∙ cong (fst post) (sym (first-at-one 8)) ∙ p ∙ sym (pres1 (snd (second-stem 6))))
                ∙ retEq f (0 , tt)))
          in subst P (secEq e x) (ℤ/2-elim {A = λ b → P (fst e b)}
            (λ _ → pres1 (snd (first 8))) (λ p → Empty.rec (nonzero p)) (invEq e x))

        top : (α : S₊∙ 12 →∙ C) → ∣ A.q ∘∙ α ∣₂ ≡ 1π' 12
        top α = inject ∣ A.q ∘∙ α ∣₂ (cong ∣_∣₂
          (sym (∘∙-assoc (η 7) A.q α) ∙ cong (_∘∙ α) consecutive
            ∙ constantPointed≡ (const∙ _ _ ∘∙ α) refl))

    abstract
      period : Exponent 24 M
      period = ST.elim (λ _ → ST.isSetPathImplicit) λ α →
        let j = π'∘∙Hom 11 i
        in T.rec (ST.squash₂ _ _) (λ { (z , p) →
          cong (pos 24 ℤ[ M ]·_) (sym p) ∙ sym (homPresℤ· j z (pos 24))
            ∙ cong (fst j) (EnhancedDegrees.third 4 z) ∙ pres1 (snd j) })
          (A.image 11 (5 , refl) ∣ α ∣₂ (top α))

      compose : (α : S₊∙ 12 →∙ C) → (x : fst X) →
        pos 24 ℤ[ Y ]· fst (π'∘∙Hom 18 α) x ≡ 1π' 19
      compose α = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        let by = StableRight.precompose 7 3 u C
        in sym (homPresℤ· by ∣ α ∣₂ (pos 24)) ∙ cong (fst by) (period ∣ α ∣₂) ∙ pres1 (snd by)

      triple : (α : S₊∙ 12 →∙ C) (z : π' 12 (S₊∙ 5)) →
        isInKer (π'∘∙Hom 18 α) (pos 3 ℤ[ X ]· fst E z)
      triple α z =
        let thirty = sym (homPresℤ· E z (pos 30))
              ∙ cong (fst E) (Chart.period 29 _ twelve-five z) ∙ pres1 (snd E)
            d = Chart.divide 239 X (seventh-stem 3) 29 8 refl (fst E z) thirty
            y = fst d
            h = π'∘∙Hom 18 α
        in cong (fst h) (cong (pos 3 ℤ[ X ]·_) (sym (snd d)) ∙ sym (multiply X y 3 8))
          ∙ homPresℤ· h y (pos 24) ∙ compose α y

      vanish : (α : S₊∙ 12 →∙ C) (z : π' 12 (S₊∙ 5)) →
        isInKer (π'∘∙Hom 18 α) (pos 9 ℤ[ X ]· fst E z)
      vanish α z =
        let h = π'∘∙Hom 18 α
        in cong (fst h) (multiply X (fst E z) 3 3)
          ∙ homPresℤ· h (pos 3 ℤ[ X ]· fst E z) (pos 3)
          ∙ cong (pos 3 ℤ[ Y ]·_) (triple α z) ∙ rUnitℤ· Y (pos 3)

private
  module EtaMembership where
    -- A null composite into a cofiber lifts through the attaching map
    -- after one suspension, without a connectivity assumption. Project
    -- the chosen paths by the connecting map and use them as meridians.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun)
    import Cubical.HITs.Pushout as P
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
    open import HopfInvariantOne.Geometry.CofiberCounit using (connecting; module PointedArrow)
    open import StemSeven.EtaPre using (module With)

    module Through {X Y : Type₀} (a : X → Y) where
      private
        q = connecting a
        meridians : (z : P.cofib a) → north ≡ suspFun a (q z)
        meridians (P.inl _) = refl
        meridians (P.inr x) = merid x
        meridians (P.push x i) j = merid (a x) (i ∧ j)

        reads : (z : P.cofib a) (p : P.inl tt ≡ z) →
          cong (suspFun a) (cong q p) ≡ meridians z
        reads z = J (λ z p → cong (suspFun a) (cong q p) ≡ meridians z) refl

      module At {Z : Type₀} (u : Z → Y) (p : (z : Z) → Path (P.cofib a) (P.inl tt) (P.inr (u z))) where
        lift : Susp∙ Z →∙ Susp∙ X
        fst lift north = north
        fst lift south = south
        fst lift (merid z i) = q (p z i)
        snd lift = refl

        agreement : (suspFun a , refl) ∘∙ lift ≡ (suspFun u , refl)
        agreement = ΣPathP (funExt (λ { north → refl ; south → refl
          ; (merid z i) j → reads _ (p z) j i }) , sym (rUnit refl))

    abstract
      suspended-kernel : {m n : ℕ} (a : S₊∙ (suc m) →∙ S₊∙ (suc n)) (k : ℕ)
        (x : π' (suc k) (S₊∙ (suc n))) →
        isInKer (π'∘∙Hom k (PointedArrow.quotient a)) x →
        isInIm (π'∘∙Hom (suc k) (suspMap m a))
          (fst (suspMapπ'Hom {A = S₊∙ (suc n)} k) x)
      suspended-kernel {m} {n} a k = ST.elim
        (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁))) λ u null →
          T.map (finish u) (Iso.fun (ST.PathIdTrunc₀Iso
            {a = PointedArrow.quotient a ∘∙ u} {b = const∙ _ _}) null)
        where
        finish : (u : S₊∙ (suc k) →∙ S₊∙ (suc n)) →
          PointedArrow.quotient a ∘∙ u ≡ const∙ _ _ →
          Σ[ v ∈ π' (suc (suc k)) (S₊∙ (suc (suc m))) ]
            fst (π'∘∙Hom (suc k) (suspMap m a)) v ≡ ∣ suspMap k u ∣₂
        finish u h = ∣ R.lift ∣₂ , cong ∣_∣₂
          (cong (_∘∙ R.lift) (sym (With.to-normal a)) ∙ R.agreement ∙ With.to-normal u)
          where module R = Through.At (fst a) (fst u) (λ z → sym (cong (λ b → fst b z) h))

    open import LowProducts using (η)
    open import TenthImage using (times-three)
    open import ThreeImage using (module JamesLift)
    open import EpsilonAdjustment using (ModuloEta; adjust)
    open import LowerPeriod using (Epsilon)

    i₉ = PointedArrow.quotient (η 6)
    project = π'∘∙Hom 18 i₉

    -- The cofiber test is at S⁹, one sphere before the required
    -- η₁₀-membership. At S¹⁰ alone a Whitehead term could intervene.
    Null : JamesLift.Choice → Type₀
    Null c = isInKer project (times-three 9 (JamesLift.ε′ c))

    abstract
      member : (c : JamesLift.Choice) → Null c → ModuloEta c
      member c = suspended-kernel (η 6) 18 (times-three 9 (JamesLift.ε′ c))

      erase : (c : JamesLift.Choice) → Null c →
        T.∥ Σ[ d ∈ JamesLift.Choice ] Epsilon d ∥₁
      erase c p = adjust c (member c p)

private
  module ConeEight where
    -- Test the action of π₁₁(Cη₉) on the two marked axes of stem eight.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    import EighthClassification as E
    import SigmaSwap
    import EtaConeKernel as K

    open IsGroupHom
    private
      C = K.Cone.Cofiber
      e = E.eighth-stem 1
      module A = GroupStr (snd E.Klein)
      module B = GroupStr (snd (π'Gr 18 C))

    First = (v : S₊∙ 11 →∙ C) →
      fst (π'∘∙Hom 18 v) (fst (suspMapπ'Hom {A = S₊∙ 10} 17) E.ν̄) ≡ 1π' 19

    module With (first : First) (v : S₊∙ 11 →∙ C) where
      private
        h = π'∘∙Hom 18 v
        t = compGroupHom (GroupEquiv→GroupHom e) h
        abstract
          left : isInKer t E.e₁
          left = cong (fst h) (E.eighth-stem-at-first 1) ∙ first v

          right : isInKer t E.e₂
          right = cong (fst h) (E.eighth-stem-at-second 1) ∙ SigmaSwap.finish K.even v

          pair : (a b : fst E.C₂) → isInKer t (a , b)
          pair = ℤ/2-elim {A = λ a → (b : fst E.C₂) → isInKer t (a , b)}
            (ℤ/2-elim {A = λ b → isInKer t (fst A.1g , b)} (pres1 (snd t)) right)
            (ℤ/2-elim {A = λ b → isInKer t (fst E.e₁ , b)}
              left (pres· (snd t) E.e₁ E.e₂ ∙ cong₂ B._·_ left right ∙ B.·IdL _))

      abstract
        vanish : (x : π' 19 (S₊∙ 11)) → isInKer h x
        vanish x = cong (fst h) (sym (secEq (fst e) x)) ∙ pair (fst y) (snd y)
          where
          y : fst E.Klein
          y = invEq (fst e) x

-- A first bound with no hypothesis about the collapse of the James
-- lift. A lift that vanishes in the cone gives a second halving.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; ·-comm; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; isPropImageBound)
open import StemThree.BoundTransfers using (group-surjection-bound)
open import TenthSuspensions using (A; E₉; E₁₀; onto-nine; onto-ten)
open import TenthImage using (times-five; times-four; times-three; descend; twenty-four)
open import OctonionicSquare using (module Tenth)
open import ThreeImage using (module JamesLift)
import TenthKernels as K
import PowerImage
import StableLower as S
import LowerPeriod as L
import MarkedNullHopf as Mark

private
  module P = PowerImage.With Mark.opposite-at-two
  module B = S.Estimates

abstract
  four-three : (x : fst (A 3)) → times-three 4 x ≡ 1π' 19
  four-three = B.Period.four-three

  period : (x : fst (A 9)) → pos 24 ℤ[ A 9 ]· x ≡ 1π' 19
  period x = T.rec (ST.squash₂ _ _) (λ { (v , e) → sym e ∙ four-three v }) (P.twenty-four x)

  odd : ImageBound 3 (times-five 8)
  odd = B.odd

  eight : ImageBound 8 (times-four 9)
  eight = B.eight

  rough : ImageBound 48 (fst Tenth.double)
  rough = descend 3 {8} {3} eight odd

  stable : (k : ℕ) → ImageBound k (fst Tenth.double) → Bound k (fst (A 12))
  stable k small = K.last k
    (group-surjection-bound E₁₀ onto-ten (group-surjection-bound E₉ onto-nine
      (subst (λ n → Bound n (fst (A 9))) (·-comm 2 k) (Tenth.from-image k small))))

  first-bound : Bound 48 (fst (A 12))
  first-bound = stable 48 rough

Solution = T.∥ Σ[ c ∈ JamesLift.Choice ] L.Epsilon c ∥₁

module With (solved : Solution) where
  abstract
    twice : (x : fst (A 4)) → times-four 2 x ≡ 1π' 19
    twice x = T.rec (ST.squash₂ _ _) (λ { (c , h) →
      B.Period.period Mark.opposite-at-two c h x }) solved

    even : ImageBound 4 (times-four 9)
    even = T.rec (isPropImageBound 4 (times-four 9)) (λ { (c , h) → B.even c h }) solved

    image : ImageBound 24 (fst Tenth.double)
    image = twenty-four even odd

    nine : Bound 48 (fst (A 9))
    nine = Tenth.from-image 24 image

    upper : Bound 24 (fst (A 12))
    upper = stable 24 image

abstract
  from-cone : ((c : JamesLift.Choice) → EtaMembership.Null c) → Solution
  from-cone vanishes = T.rec T.squash₁ (λ c → EtaMembership.erase c (vanishes c)) JamesLift.exists
import JamesCone
import EtaConeKernel

-- The two axes suffice for every cone map on the suspended James
-- quotient. The lower five-sphere term vanishes separately.
module Through (first : ConeEight.First) where
  abstract
    epsilon : (c : JamesLift.Choice) → EtaMembership.Null c
    epsilon c = JamesCone.kill ConeTop.vanish (ConeEight.With.vanish first) (fst c)

    solved : Solution
    solved = from-cone epsilon

  open With solved public
