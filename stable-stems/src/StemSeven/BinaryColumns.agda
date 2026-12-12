{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BinaryColumns where

import Cubical.HITs.PropositionalTruncation as T

private
  module RelativeThree where
    -- Collapse A first, making the pair highly connected. A sphere
    -- in C which dies in C/B has a triple dying already in C/A.
    open import Cubical.Foundations.Prelude hiding (lower)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.PairCollapse using (inc)
    open import StemSeven.PeriodCarry using (Everywhere; module On)

    module Along {A B C : Type₀} (f : A → B) (g : B → C) (b : B)
      (ca : isConnected 6 (P.cofib f)) (cg : isConnectedFun 7 g)
      (e : Everywhere 3 (P.cofib f)) where

      X : Pointed₀
      X = C , g b
      h = g ∘ f
      W : Pointed₀
      W = P.cofib h , P.inr (g b)
      q : X →∙ P.cofib∙ g
      q = P.inr , sym (P.push b)
      r : X →∙ W
      r = P.inr , refl
      quot = π'∘∙Hom 8 q
      project = π'∘∙Hom 8 r

      private
        Y = P.Pushout (inc f) g
        left : P.cofib f → Y
        left = P.inl
        right : C → Y
        right = P.inr
        module M = On left ca (inlConnected 7 (inc f) g cg)
        module D = P.PushoutDistr (λ _ → tt) (inc f) g
        lower : P.cofib f → P.cofib h
        lower (P.inl tt) = P.inl tt
        lower (P.inr x) = P.inr (g x)
        lower (P.push a i) = P.push a i

        back : Y → P.cofib h
        back (P.inl x) = lower x
        back (P.inr y) = P.inr y
        back (P.push b i) = P.inr (g b)

        abstract
          lift-null : (x : C) → P.inr x ≡ pt (P.cofib∙ g) →
            inc left (right x) ≡ P.inl tt
          lift-null x p = sym (Iso.ret D.PushoutDistrIso _) ∙ cong D.PushoutDistrInv p

          via : (y : S₊∙ 9 →∙ W) → (z : S₊ 9 → P.cofib f) →
            ((x : S₊ 9) → lower (z x) ≡ fst y x) →
            pos 3 ℤ[ π'Gr 8 W ]· ST.∣ y ∣₂ ≡ 1π' 9
          via y z u = let a = z (ptSn 9)
                          v = u (ptSn 9)
                          t : (P.cofib f , a) →∙ W
                          t = lower , v ∙ snd y
                          l = π'∘∙Hom 8 t
                          eq : t ∘∙ (z , refl) ≡ y
                          eq = ΣPathP (funExt u , (sym (lUnit (v ∙ snd y)) ◁ λ i → compPath-filler' v (snd y) (~ i)))
                      in cong (pos 3 ℤ[ π'Gr 8 W ]·_) (sym (cong ST.∣_∣₂ eq))
                        ∙ sym (homPresℤ· l ST.∣ z , refl ∣₂ (pos 3))
                        ∙ cong (fst l) (e a ST.∣ z , refl ∣₂) ∙ IsGroupHom.pres1 (snd l)

          shrink : (y : S₊∙ 9 →∙ X) → q ∘∙ y ≡ const∙ _ _ →
            pos 3 ℤ[ π'Gr 8 W ]· ST.∣ r ∘∙ y ∣₂ ≡ 1π' 9
          shrink y p = T.rec (ST.squash₂ _ _) (λ { (z , u) →
            via (r ∘∙ y) z (λ x → cong back (u x)) })
            (M.factor (right ∘ fst y) (P.inl tt)
              (λ x → lift-null (fst y x) (cong (λ v → fst v x) p)))

      abstract
        triple : (x : π' 9 X) → isInKer quot x →
          isInKer project (pos 3 ℤ[ π'Gr 8 X ]· x)
        triple = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ y p →
          homPresℤ· project ST.∣ y ∣₂ (pos 3)
          ∙ T.rec (ST.squash₂ _ _) (shrink y) (Iso.fun ST.PathIdTrunc₀Iso p)

private
  module TripleSize where
    -- The readout of the kernel of the top projection factors into
    -- the stable readout of Σ³A. The other factor needs four labels.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Nat using (ℕ; _·_)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
    open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
    open import StemThree.FiniteFamilyBound
    open import StemThree.GroupImageBound using (extension)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.ProjectiveExtension using (L; module Sphere)
    open import StemSeven.SphereAction using (module Read)
    open import StemSeven.TripleRead using (E; Values; read; factor)
    open import StemSeven.PeriodCarry using (Everywhere)

    S = π'Gr 9 (S₊∙ 3)
    image : fst S → π' 16 (S₊∙ 9)
    image x = fst E (pos 15 ℤ[ S ]· x)

    module Along {A B C : Type₀} (f : A → B) (g : B → C) (b : B)
      (ca : isConnected 6 (P.cofib f)) (cg : isConnectedFun 7 g)
      (e : Everywhere 3 (P.cofib f)) (a : isConnected 4 A)
      (step : isConnectedFun 5 (g ∘ f)) (eval : C → L) where

      open RelativeThree.Along f g b ca cg e
      module R = Read.Along 8 X eval
      first = eval ∘ h
      private
        G = π'Gr 8 X
        scale : GroupHom G G
        scale = (pos 3 ℤ[ G ]·_) , makeIsGroupHom (ℤ·isHom (pos 3) (Group→AbGroup G (π'-comm 7)))
        up = compGroupHom R.read E
        test = compGroupHom scale up
        Seen : π' 16 (S₊∙ 9) → Type₀
        Seen z = T.∥ Σ[ w ∈ Values first ] read first w ≡ z ∥₁

        abstract
          reach : (x : fst G) → isInKer project x → Seen (fst up x)
          reach = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁))) λ y p →
            T.rec T.squash₁ (λ u → subst Seen (cong (fst E) (R.natural y))
              (factor h a step eval (fst y) (pt W) (λ x → cong (λ v → fst v x) u)))
              (Iso.fun (ST.PathIdTrunc₀Iso {a = r ∘∙ y} {b = const∙ _ _}) p)

      abstract
        size : Bound 4 (π' 9 (P.cofib∙ g)) →
          ((x : fst S) → isInIm R.read (pos 5 ℤ[ S ]· x)) →
          (n : ℕ) → ImageBound n (read first) → ImageBound (4 · n) image
        size bound rep n small = image-via image (fst test)
          (λ x → T.map (λ { (u , p) → u , cong (fst E)
            (homPresℤ· R.read u (pos 3) ∙ cong (pos 3 ℤ[ S ]·_) p ∙ sym (multiply S x 3 5)) }) (rep x))
          (extension test quot {m = 4} {n = n} (λ l k → bound l (fst quot ∘ k))
            (image-via (fst test ∘ fst) (read first) (λ { (x , p) → reach _ (triple x p) }) small))

private
  module MooreFourSize where
    -- Both possible columns have size at most two.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat using (ℕ; _+_; _∸_)
    open import Cubical.Data.Nat.Order using (_≤_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected; ptSn)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap
      using (suspMapπ'Hom; isConnectedSuspMap; isSurjectiveSuspMap)
    open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
    open import StemThree.FiniteFamilyBound
    open import StemThree.GroupImageBound using (extension-from-lift)
    open import StemThree.BoundTransfers using (group-surjection-bound)
    open import StemThree.SmallSphereBounds using (five-four-bound; five-three-bound)
    import StemSeven.MooreCone as Cone

    private
      raise : (k : ℕ) → Bound 2 (π' (3 + k) (S₊∙ (2 + k)))
          → Bound 2 (π' (4 + k) (S₊∙ (3 + k)))
      raise k = group-surjection-bound (suspMapπ'Hom {A = S₊∙ (2 + k)} (2 + k))
        (isSurjectiveSuspMap k)

      step : (k : ℕ) → 1 ≤ ((2 + k) + (3 + k) ∸ (4 + k))
          → Bound 2 (π' (5 + k) (S₊∙ (3 + k)))
          → Bound 2 (π' (6 + k) (S₊∙ (4 + k)))
      step k conn = group-surjection-bound
        (suspMapπ'Hom {A = S₊∙ (3 + k)} (4 + k))
        (ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
          T.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
            (isConnectedSuc→isSurjection {n = 0}
              (isConnectedFun≤ 1 _ _ conn (isConnectedSuspMap (4 + k) (2 + k))) f))

      abstract
        eight : Bound 2 (π' 8 (S₊∙ 7))
        eight = raise 4 (raise 3 (raise 2 five-four-bound))
        nine : Bound 2 (π' 9 (S₊∙ 7))
        nine = step 3 (3 , refl) (step 2 (2 , refl) (step 1 (1 , refl)
          (step 0 (0 , refl) five-three-bound)))

    module On (f : S₊ 7 → S₊ 7) where
      open Cone.On 6 f
      abstract
        size : Bound 4 (π' 9 Y)
        size = extension-from-lift idGroupHom ∂ (fst push)
          (λ l g → group-surjection-bound R (cover (4 , refl)) eight l (fst ∂ ∘ g))
          exact (source-bound (fst push)
            (Tr.rec (isPropBound 2 (π' 9 X))
              (λ p → subst (λ a → Bound 2 (π' 9 (S₊ 7 , a))) p nine)
              (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) (ptSn 7) (f (ptSn 7))))))

private
  module FourSkeleton where
    -- A bound on the sixfold suspension of the binary part of π₁₀(S³)
    -- follows from a bound on values through Σ³X₄ and four labels.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (_≃_)
    open import Cubical.Foundations.Univalence using (ua)
    open import Cubical.Data.Nat using (ℕ; suc; _·_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Morphisms using (isInIm)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemThree.FiniteFamilyBound
    open import StemSeven.ProjectiveExtension using (L)
    open import StemSeven.PairCollapse using (inc; pair; collapse)
    open import StemSeven.CellChain using (Chain; module On)
    open import StemSeven.MooreJamesCell using (R)
    open import StemSeven.CircleExponents using (Exponent)
    open import StemSeven.SphereAction using (module Read)
    open import StemSeven.PeriodCarry using (Everywhere; transport-period)
    open TripleSize using (S; image; module Along)
    import StemSeven.ChainEight as Eight

    import StemSeven.TripleRead as Triple

    private
      cone : (n : ℕ) (f : S₊ (suc n) → S₊ (suc n)) → isConnected (suc (suc n)) (P.cofib f)
      cone n f = isConnectedCofib n (isConnectedFunCancel' f (λ _ → tt) (suc n)
        (isConnected→isConnectedFun _ (sphereConnected (suc n)))
        (isConnected→isConnectedFun _ (isConnectedSubtr (suc n) 1 (sphereConnected (suc n)))))

      abstract
        transfer : {A B : Type₀} → A ≃ B → isConnected 2 B →
          (b : B) → Bound 4 (π' 9 (B , b)) → (a : A) → Bound 4 (π' 9 (A , a))
        transfer {A} {B} e cb b p = subst (λ X → (x : X) → Bound 4 (π' 9 (X , x))) (sym (ua e))
          (λ b' → Tr.rec (isPropBound 4 _)
            (λ q → subst (λ z → Bound 4 (π' 9 (B , z))) q p)
            (fst (isConnectedPath 1 cb b b')))

    module For (t : Chain R) where
      open On t
      open Eight.For t using (read₈; X₈; Reaches)
      f = inc a₅ ∘ inc a₄
      g = inc a₇ ∘ inc a₆
      bottom = read₈ ∘ g ∘ f
      low = Triple.read bottom
      u = collapse ∘ a₅

      private
        b : P.cofib a₅
        b = P.inl tt
        X : Pointed₀
        X = X₈ , g b
        module M = Read.Along 8 X read₈
        v = collapse ∘ a₇

        abstract
          ca : isConnected 4 X₄
          ca = cone 2 a₃
          cf : isConnectedFun 5 f
          cf = isConnectedComp (inc a₅) (inc a₄) 5
            (inrConnected 5 (λ _ → tt) a₅ (isConnected→isConnectedFun 5 (isConnectedSubtr 5 1 (sphereConnected 5))))
            (inrConnected 5 (λ _ → tt) a₄ (isConnected→isConnectedFun 5 (sphereConnected 4)))
          cg : isConnectedFun 7 g
          cg = isConnectedComp (inc a₇) (inc a₆) 7
            (inrConnected 7 (λ _ → tt) a₇ (isConnected→isConnectedFun 7 (isConnectedSubtr 7 1 (sphereConnected 7))))
            (inrConnected 7 (λ _ → tt) a₆ (isConnected→isConnectedFun 7 (sphereConnected 6)))
          ch : isConnectedFun 5 (g ∘ f)
          ch = isConnectedComp g f 5 (isConnectedFunSubtr 5 2 _ cg) cf
          cb : isConnected 2 X₈
          cb = isConnectedFun→isConnected 2 (isConnectedFunCancel (g ∘ f) (λ _ → tt) 1
            (isConnectedFunSubtr 1 4 _ ch) (isConnected→isConnectedFun 2 (isConnectedSubtr 2 2 ca)))
          cq : isConnected 6 (P.cofib f)
          cq = subst (isConnected 6) (sym (ua (pair a₄ a₅))) (cone 4 u)
          high : Bound 4 (π' 9 (P.cofib∙ g))
          high = transfer (pair a₆ a₇) (isConnectedSubtr 2 6 (cone 6 v)) (P.inl tt) (MooreFourSize.On.size v) (P.inl tt)
          rep : (x : fst S) → Reaches x → isInIm M.read x
          rep x = T.rec T.squash₁ (λ { (y , p) → Tr.rec T.squash₁
            (λ q → T.∣ ST.∣ y , q ∣₂ , sym (M.natural (y , q)) ∙ p ∣₁)
            (fst (isConnectedPath 1 cb (y (ptSn 9)) (g b))) })

      abstract
        size : Exponent 3 (π'Gr 8 (P.cofib∙ u)) →
          ((x : fst S) → Reaches (pos 5 ℤ[ S ]· x)) →
          (n : ℕ) → ImageBound n low → ImageBound (4 · n) image
        size e r = Along.size f g b cq cg
          (transport-period 3 (pair a₄ a₅) (isConnectedSubtr 2 4 (cone 4 u)) (P.inl tt) e)
          ca ch read₈ high (λ x → rep _ (r x))

-- The fourth stem has been computed in FourthStem. Lower stems five and six
-- suffice to leave at most four possible values after 15 and E.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound)

open import StemSeven.EnhancedChain using (Enhanced; stages)
open import StemSeven.BinaryPeriod using (NineFive; module Using)
open import StemSeven.FromThree using (S)
open import StemSeven.TripleRead using (E)
open import StemSeven.LowerStableStems public using (Fourth; Fifth; Sixth)

import StemSeven.LowerReadZero as Z
import StemSeven.JamesEight as J

Image : Type₀
Image = ImageBound 4 (λ x → fst E (pos 15 ℤ[ S ]· x))

private
  module For (e : Enhanced) where
    open Enhanced e
    module A = FourSkeleton.For t
    abstract
      size : NineFive → Fourth → Fifth → Sixth → Image
      size low four five six = A.size (Using.six e low) (J.For.times-five t) 1
        (Z.Using.small four five six a₃ A.bottom)

abstract
  size : NineFive → Fourth → Fifth → Sixth → Image
  size low four five six = T.rec (isPropImageBound 4 (λ x → fst E (pos 15 ℤ[ S ]· x)))
    (λ e → For.size e low four five six) stages
