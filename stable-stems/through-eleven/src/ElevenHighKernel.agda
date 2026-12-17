{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenHighKernel where

private
  module WhiteheadReflection where
    -- A reflection of the target fixes the Whitehead square but acts
    -- by negation on the suspended subgroup. In the critical dimension
    -- this bounds the intersection of image and kernel by exponent two.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; rCancel)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc; _+_; snotz)
    open import Cubical.Data.Int using (ℤ; pos; abs; ·lCancel)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn
    open import Cubical.HITs.Sn.Multiplication
    open import Cubical.HITs.Susp using (north; south; merid; suspFun)
    open import Cubical.HITs.Join using (join; inl; inr; push; join→)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; -Π)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Homotopy.Connected using (isConnectedPathP; isConnectedSubtr')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (isInKer; GroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; ℤ·≡·; rUnitℤ·)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    import HopfKernel.Brunerie as Whitehead

    module On (u : ℕ) where
      d = suc (suc u)
      n = suc d
      m = suc u + d
      module W = Whitehead.Critical (suc u)
      module G = GroupStr (snd W.G)
      A = π'Gr m (S₊∙ d)
      E = suspMapπ'Hom {A = S₊∙ d} m
      reflection : S₊∙ n →∙ S₊∙ n
      reflection = invSphere' , refl
      R = π'∘∙Hom (d + d) reflection

      private
        Jn = join (S₊ d) (S₊ d)
        flip-both : Jn → Jn
        flip-both = join→ invSphere invSphere
        chart = join→Sphere d d
        back = sphere→Join d d
        w = fst ([_∣_]-pre {n = d} {m = d} (idfun∙ (S₊∙ n)) (idfun∙ (S₊∙ n)))
        loop : (a : S₊ d) → ptSn n ≡ ptSn n
        loop a = σS a ∙ refl

        abstract
          -- The two signs cancel on the join, as in SquareOrder.
          label : (a b : S₊ d) → invSphere a ⌣S invSphere b ≡ a ⌣S b
          label a b = ⌣Sinvₗ a (invSphere b) ∙ cong invSphere (⌣Sinvᵣ a b)
            ∙ invSphere² (d + d) (a ⌣S b)

          unchanged : (z : Jn) → chart (flip-both z) ≡ chart z
          unchanged (inl a) = refl
          unchanged (inr b) = refl
          unchanged (push a b i) j = cong σS (label a b) j i

          cancel : (z : Jn) → flip-both z ≡ z
          cancel z = sym (Iso.ret (IsoSphereJoin d d) (flip-both z))
            ∙ cong back (unchanged z) ∙ Iso.ret (IsoSphereJoin d d) z

          reverse : (a : S₊ d) → cong invSphere' (loop a) ≡ loop (invSphere a)
          reverse a = cong (cong invSphere') (sym (rUnit _))
            ∙ cong-∙ invSphere' (merid a) (sym (merid (ptSn d)))
            ∙ cong (cong invSphere' (merid a) ∙_) (rCancel (merid (ptSn d)))
            ∙ sym (rUnit _) ∙ sym (σ-invSphere (suc u) a) ∙ rUnit _

          reflect : (z : Jn) → invSphere' (w z) ≡ w (flip-both z)
          reflect (inl a) = refl
          reflect (inr b) = refl
          reflect (push a b i) j =
            (cong-∙ invSphere' (loop b) (loop a) ∙ cong₂ _∙_ (reverse b) (reverse a)) j i

          same : fst (reflection ∘∙ W.w) ≡ fst W.w
          same = funExt λ s → reflect (back s) ∙ cong w (cancel (back s))

        straight : (S₊∙ (suc m) →∙ S₊∙ d) → S₊∙ (suc (suc m)) →∙ S₊∙ n
        straight f = suspFun (fst f) , refl

        normalize : (f : S₊∙ (suc m) →∙ S₊∙ d) → straight f ≡ suspMap m f
        normalize f k .fst north = north
        normalize f k .fst south = merid (ptSn d) (~ k)
        normalize f k .fst (merid a i) = compPath-filler (merid (fst f a)) (sym (merid (ptSn d))) k i
        normalize f k .snd = refl

        natural : (f : S₊∙ (suc m) →∙ S₊∙ d) (x : S₊ (suc m))
          → cong (fst (straight f)) (σSn (suc m) x) ≡ σSn d (fst f x)
        natural f x = cong-∙ (fst (straight f)) (merid x) (sym (merid (ptSn (suc m))))
          ∙ cong (λ z → merid (fst f x) ∙ sym (merid z)) (snd f)

        reflected : (f : S₊∙ (suc m) →∙ S₊∙ d) → reflection ∘∙ straight f ≡ -Π (straight f)
        fst (reflected f k) north = north
        fst (reflected f k) south = north
        fst (reflected f k) (merid x j) = natural f x (~ k) (~ j)
        snd (reflected f k) = sym (rUnit refl) k

      abstract
        fixed : fst R W.square ≡ W.square
        fixed = Tr.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂ (ΣPathP (same , p)))
          (fst (isConnectedPathP 1 {A = λ i → same i (ptSn (suc (d + d))) ≡ ptSn n}
            (isConnectedSubtr' (suc u) 2 (isConnectedPathSⁿ d _ _))
            (snd (reflection ∘∙ W.w)) (snd W.w)))

        negative : (x : fst A) → fst R (fst E x) ≡ G.inv (fst E x)
        negative = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ST.∣_∣₂ (cong (reflection ∘∙_) (sym (normalize f)) ∙ reflected f ∙ cong -Π (normalize f))

        twice : (x : fst A) → isInKer W.E (fst E x) → pos 2 ℤ[ W.G ]· fst E x ≡ 1π' (suc (d + d))
        twice x z = T.rec (ST.squash₂ _ _) (λ { (k , p) →
          cong (y G.·_) (G.·IdR y ∙ sym p ∙ cong (k ℤ[ W.G ]·_) (sym fixed)
            ∙ sym (homPresℤ· R W.square k) ∙ cong (fst R) p ∙ negative x)
          ∙ G.·InvR y }) (W.kernel→multiple y z)
          where
          y : fst W.G
          y = fst E x

      -- In even target dimensions the integral Hopf invariant supplies
      -- the infinite-order hypothesis. Thus the intersection is trivial.
      module Infinite (infinite : (z : ℤ) → z ℤ[ W.G ]· W.square ≡ G.1g → z ≡ pos 0) where
        private
          column : GroupHom ℤGroup W.G
          column = (_ℤ[ W.G ]· W.square) , makeIsGroupHom (distrℤ· W.G W.square)

        abstract
          torsion-free : (k : ℕ) (y : fst W.G) → pos (suc k) ℤ[ W.G ]· y ≡ G.1g →
            isInKer W.E y → y ≡ G.1g
          torsion-free k y t e = T.rec (G.is-set _ _) (λ { (z , p) →
            sym p ∙ cong (fst column) (·lCancel (pos (suc k)) z (pos 0)
              (infinite _ (cong (fst column) (ℤ·≡· (pos (suc k)) z)
                ∙ homPresℤ· column z (pos (suc k)) ∙ cong (pos (suc k) ℤ[ W.G ]·_) p ∙ t)
                ∙ sym (ℤ·≡· (pos (suc k)) (pos 0) ∙ rUnitℤ· ℤGroup (pos (suc k))))
              (λ q → snotz (cong abs q))) }) (W.kernel→multiple y e)

          descend : (x : fst A) → isInKer W.E (fst E x) → isInKer E x
          descend x p = torsion-free 1 (fst E x) (twice x p) p

-- The eleventh-stem suspensions from S⁹ through S¹³.
-- Odd-dimensional Whitehead squares are killed by two, and
-- the intermediate column on S¹⁰ has source the second stem.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _·_; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (two; compose; eight; Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableSecond using (second-stem)
open import LowProducts using (module StableRight)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
import HopfKernel.Brunerie as Whitehead
import NineKernel as Kernel
import SquareOrder
open IsGroupHom using (pres1)

module Nine = Kernel.James 7
module Ten = Kernel.James 8
module Eleven = Kernel.James 9
module Twelve = Whitehead.Critical 10
module N = Nine.Degree 18
module Tn = Ten.Degree 19
module El = Eleven.Degree 20

A₉ = π'Gr 19 (S₊∙ 9)
A₁₀ = π'Gr 20 (S₊∙ 10)
A₁₁ = π'Gr 21 (S₊∙ 11)
A₁₂ = π'Gr 22 (S₊∙ 12)
E₉ = N.E
E₁₀ = Tn.E
E₁₁ = El.E
E₁₂ = Twelve.E

private
  abstract
    -- Stable precomposition is additive even when the left factor
    -- is unstable, as it is for both of the Whitehead squares here.
    binary : {X : Pointed₀} (s k : ℕ) (w : S₊∙ (Stem.dimension s k) →∙ X)
      → pos 2 ℤ[ π'Gr (suc (k + s)) X ]· ST.∣ w ∣₂ ≡
          1π' (Stem.dimension s k)
      → (x : fst (Stem.G s k)) →
        pos 2 ℤ[ π'Gr (Stem.index s k) X ]· fst (π'∘∙Hom (Stem.index s k) w) x
          ≡ 1π' (suc (Stem.index s k))
    binary {X} s k w p = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      let f = StableRight.precompose s k u X
      in sym (homPresℤ· f ST.∣ w ∣₂ (pos 2)) ∙ cong (fst f) p ∙ pres1 (snd f)

abstract
  nine : (x : fst A₉) → isInKer E₉ x → pos 2 ℤ[ A₉ ]· x ≡ 1π' 20
  nine x z = T.rec (ST.squash₂ _ _) (λ { (v , q) → cong (pos 2 ℤ[ A₉ ]·_) (sym q)
    ∙ binary 3 12 Nine.W.w (SquareOrder.OddSquare.On.twice 6 32 refl) v })
    (N.preimage (5 , refl) (4 , refl) x z)

  ten : (x : fst A₁₀) → isInKer E₁₀ x → pos 2 ℤ[ A₁₀ ]· x ≡ 1π' 21
  ten x z = T.rec (ST.squash₂ _ _) (λ { (v , q) → cong (pos 2 ℤ[ A₁₀ ]·_) (sym q)
    ∙ sym (homPresℤ· Tn.attaching v (pos 2))
    ∙ cong (fst Tn.attaching) (Chart.period 1 (π'Gr 20 (S₊∙ 19)) (second-stem 15) v)
    ∙ pres1 (snd Tn.attaching) })
    (Tn.preimage (7 , refl) (6 , refl) x z)

  eleven : (x : fst A₁₁) → isInKer E₁₁ x → pos 2 ℤ[ A₁₁ ]· x ≡ 1π' 22
  eleven x z = T.rec (ST.squash₂ _ _) (λ { (v , q) → cong (pos 2 ℤ[ A₁₁ ]·_) (sym q)
    ∙ binary 1 18 Eleven.W.w (SquareOrder.OddSquare.On.twice 8 50 refl) v })
    (El.preimage (9 , refl) (8 , refl) x z)

  from-nine : (x : fst A₉) → isInKer (iterate 19 8 2) x → pos 4 ℤ[ A₉ ]· x ≡ 1π' 20
  from-nine x z = multiply A₉ x 2 2 ∙ nine _
    (homPresℤ· E₉ x (pos 2) ∙ ten (fst E₉ x) z)

-- The only suspended class in the integral kernel on S¹² is zero.
module Last = WhiteheadReflection.On.Infinite 9 (SquareOrder.EvenSquare.On.infinite 10 tt)

abstract
  from-eleven : (x : fst A₁₁) → isInKer (iterate 21 10 2) x → pos 2 ℤ[ A₁₁ ]· x ≡ 1π' 22
  from-eleven x z = eleven x (Last.descend x z)

  from-nine-stable : (x : fst A₉) → isInKer (iterate 19 8 4) x → pos 8 ℤ[ A₉ ]· x ≡ 1π' 20
  from-nine-stable x z = multiply A₉ x 4 2 ∙ from-nine _
    (homPresℤ· (iterate 19 8 2) x (pos 2) ∙ from-eleven (fst (iterate 19 8 2) x) z)

module Odd (r : ℕ) where
  p = suc (2 · r)
  private
    cancel : (G : Group₀) (m : ℕ) → Inverse p m → (x : fst G) →
      pos p ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
      pos m ℤ[ G ]· x ≡ GroupStr.1g (snd G) → x ≡ GroupStr.1g (snd G)
    cancel G m (i , e) x t z = sym (e G x t) ∙ cong (pos i ℤ[ G ]·_) z ∙ rUnitℤ· G (pos i)

  abstract
    lower : (x : fst A₉) → pos p ℤ[ A₉ ]· x ≡ 1π' 20 →
      isInKer (iterate 19 8 2) x → x ≡ 1π' 20
    lower x t z = cancel A₉ 4 (compose {m = 2} {n = 2} (two r) (two r)) x t (from-nine x z)

    upper : (x : fst A₁₁) → pos p ℤ[ A₁₁ ]· x ≡ 1π' 22 →
      isInKer (iterate 21 10 2) x → x ≡ 1π' 22
    upper x t z = cancel A₁₁ 2 (two r) x t (from-eleven x z)

    stable : (x : fst A₉) → pos p ℤ[ A₉ ]· x ≡ 1π' 20 →
      isInKer (iterate 19 8 4) x → x ≡ 1π' 20
    stable x t z = cancel A₉ 8 (eight r) x t (from-nine-stable x z)
