{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesCorrection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
import StemSeven.JamesEta as Eta
import StemSeven.JamesFourth as F

private
  module JamesExchange where
    -- An exchange lemma in stem four. The two chart changes in the join
    -- square are absorbed by Freudenthal, so there is no sign computation.
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _∸_)
    open import Cubical.Data.Nat.Order using (_≤_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
    open import Cubical.HITs.Susp using (Susp; suspFun; suspFunComp; north; south; merid)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.Join as J
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isConnectedSuspMap; suspMapπ'Hom)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    import SyntheticGeometry.BS3.Polar.JoinMaps as JM
    open import StemSeven.JamesJoin
    open import StemSeven.JamesFibre using (Map)

    private
      Null : {X Y : Type₀} → (X → Y) → Type₀
      Null {X} {Y} f = PT.∥ Σ[ y ∈ Y ] f ≡ (λ _ → y) ∥₁

      abstract
        pointed : {X Y : Pointed₀} (f : X →∙ Y)
          → Null (fst f) → ST.∣ f ∣₂ ≡ ST.∣ const∙ X Y ∣₂
        pointed {X} {Y} f = PT.rec (ST.squash₂ _ _) λ { (y , p) →
          cong ST.∣_∣₂ (change (fst f) y p (snd f)) }
          where
          change : (g : fst X → fst Y) (y : fst Y) → g ≡ (λ _ → y) →
            (q : g (pt X) ≡ pt Y) → Path (X →∙ Y) (g , q) (const∙ X Y)
          change g y p = J (λ g _ → (q : g (pt X) ≡ pt Y) →
              Path (X →∙ Y) (g , q) (const∙ X Y))
            (λ q i → (λ _ → q i) , (λ j → q (i ∨ j))) (sym p)

        free : {X Y : Pointed₀} (f : X →∙ Y) →
          ST.∣ f ∣₂ ≡ ST.∣ const∙ X Y ∣₂ → Null (fst f)
        free {Y = Y} f p = PT.map (λ q → pt Y , cong fst q) (Iso.fun ST.PathIdTrunc₀Iso p)

        raise-null : {X Y : Type₀} {f : X → Y} → Null f → Null (suspFun f)
        raise-null = PT.map (λ { (y , p) → north , cong suspFun p ∙
          funExt (λ { north → refl ; south → sym (merid y)
                    ; (merid a i) j → merid y (i ∧ ~ j) }) })

      straighten : {X : Pointed₀} (n : ℕ) (f : S₊∙ (suc n) →∙ X)
        → suspFun (fst f) ≡ fst (suspMap n f)
      straighten n f k north = north
      straighten {X} n f k south = merid (pt X) (~ k)
      straighten {X} n f k (merid a i) = compPath-filler (merid (fst f a))
        (sym (merid (pt X))) k i

      -- A one-stem map in any of the dimensions used below merely
      -- desuspends, with no basepoint required on the input map.
      abstract
        down : (m : ℕ) → 1 ≤ ((suc m + suc (suc m)) ∸ suc (suc m))
          → (f : S₊ (4 + m) → S₊ (3 + m))
          → PT.∥ Σ[ g ∈ (S₊ (3 + m) → S₊ (2 + m)) ] suspFun g ≡ f ∥₁
        down m conn f = PT.rec PT.squash₁ (λ p →
          PT.map (λ { (g , q) → fst g , straighten (2 + m) g ∙ cong fst q })
            (isConnectedSuc→isSurjection {n = 0}
              (isConnectedFun≤ 1 _ _ conn (isConnectedSuspMap (2 + m) (suc m))) (f , p)))
          (Iso.inv Tr.propTruncTrunc1Iso (fst (isConnectedSubtr' (2 + m) 1
            (isConnectedPathSⁿ (2 + m) (f (ptSn (4 + m))) (ptSn (3 + m))))))

      extend : {A B : Type₀} (m : ℕ)
        → 1 ≤ ((suc m + suc (suc m)) ∸ suc (suc m))
        → (v : (A → B) → S₊ (3 + m) → S₊ (2 + m))
        → ((f : S₊ (3 + m) → S₊ (2 + m)) → PT.∥ Σ[ g ∈ (A → B) ] v g ≡ f ∥₁)
        → (f : S₊ (4 + m) → S₊ (3 + m))
        → PT.∥ Σ[ g ∈ (A → B) ] suspFun (v g) ≡ f ∥₁
      extend m conn v lower f = PT.rec PT.squash₁ (λ { (y , p) →
        PT.map (λ { (z , q) → z , cong suspFun q ∙ p }) (lower y) }) (down m conn f)

      abstract
        four : (f : S₊ 8 → S₊ 7) → PT.∥ Σ[ g ∈ (S₊ 4 → S₊ 3) ] up 4 g ≡ f ∥₁
        four = extend 4 (4 , refl) (up 3)
          (extend 3 (3 , refl) (up 2) (extend 2 (2 , refl) (up 1) (down 1 (1 , refl))))

        eight : (f : S₊ 11 → S₊ 10) → PT.∥ Σ[ g ∈ (S₊ 3 → S₊ 2) ] up 8 g ≡ f ∥₁
        eight = extend 7 (7 , refl) (up 7) (extend 6 (6 , refl) (up 6)
          (extend 5 (5 , refl) (up 5) (extend 4 (4 , refl) (up 4)
            (extend 3 (3 , refl) (up 3) (extend 2 (2 , refl) (up 2)
              (extend 1 (1 , refl) (up 1) (down 0 (0 , refl))))))))

      up-comp : (n : ℕ) {A B C : Type₀} (g : B → C) (f : A → B)
        → up n (g ∘ f) ≡ up n g ∘ up n f
      up-comp zero g f = refl
      up-comp (suc n) g f = cong suspFun (up-comp n g f) ∙ suspFunComp (up n g) (up n f)

      U = chart 3 (S₊ 7)
      V = chart 2 (S₊ 7)
      W = chart 3 (S₊ 4)
      Z = chart 2 (S₊ 4)
      U' = left 7 (S₊ 3)
      V' = left 7 (S₊ 2)

      module Across (f : S₊ 7 → S₊ 4) (b : S₊ 3 → S₊ 2) where
        j : J.join (S₊ 7) (S₊ 3) → J.join (S₊ 7) (S₊ 2)
        j = J.join→ (idfun _) b
        k : J.join (S₊ 4) (S₊ 3) → J.join (S₊ 4) (S₊ 2)
        k = J.join→ (idfun _) b
        a = fst V ∘ j ∘ invEq U
        a' = fst Z ∘ k ∘ invEq W

        abstract
          exchange : up 3 f ∘ a ≡ a' ∘ up 4 f
          exchange = funExt λ x → sym (natural 2 f (j (invEq U x)))
            ∙ cong (fst Z) (JM.map-compose (idfun _) b f (idfun _) (invEq U x)
              ∙ sym (JM.map-compose f (idfun _) (idfun _) b (invEq U x)))
            ∙ sym (cong (fst Z ∘ k) (retEq W (J.join→ f (idfun _) (invEq U x))))
            ∙ cong a' (natural 3 f (invEq U x) ∙ cong (up 4 f) (secEq U x))

      FreeFour = (g : S₊ 7 → S₊ 3) → Null (up 2 g)

      abstract
        pass : FreeFour → (f : S₊ 7 → S₊ 4) (a : S₊ 11 → S₊ 10) → Null (up 3 f ∘ a)
        pass kill f a = PT.rec PT.squash₁ use (eight (fst V' ∘ invEq V ∘ a ∘ fst U ∘ invEq U'))
          where
          use : (Σ[ b ∈ (S₊ 3 → S₊ 2) ] up 8 b ≡ fst V' ∘ invEq V ∘ a ∘ fst U ∘ invEq U')
            → Null (up 3 f ∘ a)
          use (b , p) = PT.rec PT.squash₁ transfer (four A.a')
            where
            module A = Across f b
            align : A.a ≡ a
            align = funExt λ x → cong (fst V) (
              sym (retEq V' _) ∙ cong (invEq V') (natural-left 7 b (invEq U x)
                ∙ funExt⁻ p (fst U' (invEq U x))) ∙ retEq V' _
              ∙ cong (invEq V ∘ a) (cong (fst U) (retEq U' _) ∙ secEq U x))
              ∙ secEq V _
            transfer : (Σ[ g ∈ (S₊ 4 → S₊ 3) ] up 4 g ≡ A.a') → Null (up 3 f ∘ a)
            transfer (g , q) = subst Null
              (up-comp 4 g f ∙ cong (_∘ up 4 f) q ∙ sym A.exchange ∙ cong (up 3 f ∘_) align)
              (raise-null (raise-null (kill (g ∘ f))))
      component-injective : {A B : Type₀} (f : A → B) → isConnectedFun 2 f
        → (a b : A) → ST.∣ f a ∣₂ ≡ ST.∣ f b ∣₂ → ST.∣ a ∣₂ ≡ ST.∣ b ∣₂
      component-injective f c a b p = cong (Iso.inv Tr.setTruncTrunc2Iso)
        (sym (Iso.ret k Tr.∣ a ∣) ∙ cong (Iso.inv k) (cong (Iso.fun Tr.setTruncTrunc2Iso) p)
          ∙ Iso.ret k Tr.∣ b ∣)
        where k = connectedTruncIso 2 f c

    DoubleZero = (x : π' 7 (S₊∙ 3)) →
      fst F.E₄ (fst (suspMapπ'Hom {A = S₊∙ 3} 6) x) ≡ 1π' 9

    private
      abstract
        unbase : DoubleZero → FreeFour
        unbase kill g = PT.rec PT.squash₁ change
          (Iso.inv Tr.propTruncTrunc1Iso (fst (isConnectedSubtr 1 2
            (isConnectedPathSⁿ 2 (g (ptSn 7)) (ptSn 3)))))
          where
          change : g (ptSn 7) ≡ ptSn 3 → Null (up 2 g)
          change p = subst Null (sym (cong suspFun (straighten 6 (g , p))
            ∙ straighten 7 (suspMap 6 (g , p))))
            (free (suspMap 7 (suspMap 6 (g , p))) (kill ST.∣ (g , p) ∣₂))

    abstract
      composition : DoubleZero → (q : Map) → Eta.On.CompositionTest q
      composition kill q = Eta.W₅.kernel→multiple (fst F.E₄ ST.∣ v ∣₂)
        (component-injective (suspMap {A = S₊∙ 6} 9) (isConnectedSuspMap 9 5)
            (suspMap 8 (suspMap 7 v)) (const∙ _ _)
            (pointed (suspMap 9 (suspMap 8 (suspMap 7 v))) null ∙ sym (IsGroupHom.pres1 (snd F.E₆))))
        where
        v : S₊∙ 8 →∙ S₊∙ 4
        v = q ∘∙ Eta.η₇
        null : Null (fst (suspMap 9 (suspMap 8 (suspMap 7 v))))
        null = subst Null (sym (up-comp 3 (fst q) (fst Eta.η₇))
          ∙ cong (suspFun ∘ suspFun) (straighten 7 v)
          ∙ cong suspFun (straighten 8 (suspMap 7 v))
          ∙ straighten 9 (suspMap 8 (suspMap 7 v)))
          (pass (unbase kill) (fst q) (up 3 (fst Eta.η₇)))

-- The correction w₄ − E(a) lifts through q and has Hopf invariant
-- of absolute value two.  Its product with η₇ therefore vanishes.
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; abs·; abs→⊎)
import Cubical.Data.Nat as N
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; ℤ·-negsuc)
import HopfKernel.WhiteheadSquare as Squares
open Squares.Four using (whitehead-invariant)
open import FiveSphereFactor using (five-four-square)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspendedEtaChain using (η₄; η₅)
open import StemSeven.JamesEta using (η₆; η₇; module W₄; wη)
open import StemSeven.JamesFibre using (Map; Chart)
import StemSeven.JamesCoordinates as C

import StemSeven.JamesSuspension as S
import StemSeven.JamesResidual as R
open import StemThree.FiniteFamilyBound using (Bound)

private
  G = π'Gr 6 (S₊∙ 4)
  K = π'Gr 7 (S₊∙ 4)
  T = π'Gr 6 (S₊∙ 7)
  module U = GroupStr (snd G)
  module V = GroupStr (snd K)
  module Z = GroupStr (snd ℤGroup)
  open IsGroupHom
  H = GroupHom-HopfInvariant-π' 2
  E₃ = suspMapπ'Hom {A = S₊∙ 3} 6
  pre : π' 6 (S₊∙ 3) → π' 7 (S₊∙ 3)
  pre = ST.map (_∘∙ η₆)
  into-eta : π' 8 (S₊∙ 5) → π' 9 (S₊∙ 5)
  into-eta = ST.map (_∘∙ suspMap 7 η₇)

  Involution : (A : Group₀) → fst A → Type₀
  Involution A x = GroupStr._·_ (snd A) x x ≡ GroupStr.1g (snd A)

  send : {A B : Group₀} (f : GroupHom A B) (x : fst A) →
    Involution A x → Involution B (fst f x)
  send f x p = sym (pres· (snd f) x x) ∙ cong (fst f) p ∙ pres1 (snd f)

  abstract
    killed : isInKer F.E₄ wη
    killed = cong ST.∣_∣₂ (suspend-composite-at 6 7 W₄.w η₇)
      ∙ cong into-eta W₄.square-suspends-to-zero
      ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))

    natural : (a : π' 6 (S₊∙ 3)) → fst S.byEta (fst S.first a) ≡ fst E₃ (pre a)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      S.on-map (suspMap 5 f) ∙ sym (cong ST.∣_∣₂ (suspend-composite-at 5 6 f η₆))

    twice : (q : Map) → Involution K (fst S.byEta ST.∣ q ∣₂)
    twice q = subst (Involution K) (sym (S.on-map q))
      (send (π'∘∙Hom 7 q) ST.∣ η₇ ∣₂
        (send (suspMapπ'Hom {A = S₊∙ 6} 6) ST.∣ η₆ ∣₂
          (send (suspMapπ'Hom {A = S₊∙ 5} 5) ST.∣ η₅ ∣₂
            (send (suspMapπ'Hom {A = S₊∙ 4} 4) ST.∣ η₄ ∣₂
              (five-four-square ST.∣ η₄ ∣₂)))))

    count : (x : fst K) → Involution K x → (k : ℤ) → abs k ≡ 2 → k ℤ[ K ]· x ≡ V.1g
    count x p k eq with abs→⊎ k 2 eq
    ... | inl e = cong (_ℤ[ K ]· x) e ∙ cong (x V.·_) (V.·IdR x) ∙ p
    ... | inr e = cong (_ℤ[ K ]· x) e ∙ ℤ·-negsuc K 1 x
      ∙ cong V.inv (cong (x V.·_) (V.·IdR x) ∙ p) ∙ GroupTheory.inv1g K

module On (q : Map) (s : Chart q) where
  module A = C.On q s 5
  module B = C.On q s 6
  module Tests = Eta.On q
  a = fst (A.representative W₄.square)
  t = fst A.E a
  d = W₄.square U.· U.inv t

  private
    module L = GroupStr (snd A.D)
    post = A.Q.A→B 6
    gen : fst T
    gen = ST.∣ idfun∙ (S₊∙ 7) ∣₂
    Q : fst G
    Q = ST.∣ q ∣₂

    abstract
      lifts : isInKer A.∂ d
      lifts = pres· (snd A.∂) W₄.square _
        ∙ cong₂ L._·_ (sym (snd (A.representative W₄.square))) (presinv (snd A.∂) t)
        ∙ L.·InvR _

      weight : abs (fst H d) ≡ 2
      weight = cong abs (pres· (snd H) W₄.square _ ∙ cong (fst H W₄.square Z.·_)
        (presinv (snd H) t ∙ cong Z.inv (S.first-invariant a) ∙ GroupTheory.inv1g ℤGroup)
        ∙ Z.·IdR _) ∙ whitehead-invariant

      coefficient : (k : ℤ) → d ≡ k ℤ[ G ]· Q → abs k ≡ 2
      coefficient k r = sym (N.·-identityʳ (abs k))
        ∙ cong (abs k N.·_) (sym (S.unit q s)) ∙ sym (abs· k (fst H Q))
        ∙ cong abs (ℤ·≡· k (fst H Q) ∙ sym (homPresℤ· H Q k) ∙ cong (fst H) (sym r))
        ∙ weight

      kill-d : isInKer S.byEta d
      kill-d = PT.rec (V.is-set _ _) (λ { (u , p) →
        via (fst (πₙ'Sⁿ-gen-by-idfun 6 u)) (sym p
          ∙ cong (fst post) (snd (πₙ'Sⁿ-gen-by-idfun 6 u))
          ∙ homPresℤ· post gen (fst (πₙ'Sⁿ-gen-by-idfun 6 u))
          ∙ cong (fst (πₙ'Sⁿ-gen-by-idfun 6 u) ℤ[ G ]·_) (cong ST.∣_∣₂ (∘∙-idˡ q))) })
        (A.Q.Ker-B→fib⊂Im-A→B 5 d lifts)
        where
        via : (k : ℤ) → d ≡ k ℤ[ G ]· Q → isInKer S.byEta d
        via k r = cong (fst S.byEta) r ∙ homPresℤ· S.byEta Q k
          ∙ count (fst S.byEta Q) (twice q) k (coefficient k r)

  abstract
    correction : wη ≡ fst B.E (pre a)
    correction = sym (S.on-map W₄.w) ∙ sym (V.·IdR _)
        ∙ cong (fst S.byEta W₄.square V.·_) (sym (V.·InvL (fst S.byEta t)))
        ∙ V.·Assoc _ _ _ ∙ cong (V._· fst S.byEta t) out ∙ V.·IdL _ ∙ natural a
      where
      out : fst S.byEta W₄.square V.· V.inv (fst S.byEta t) ≡ V.1g
      out = sym (pres· (snd S.byEta) W₄.square _
        ∙ cong (fst S.byEta W₄.square V.·_) (presinv (snd S.byEta) t)) ∙ kill-d

    zero : Tests.BoundaryTest → JamesExchange.DoubleZero
    zero small x = PT.rec (ST.squash₂ _ _)
      (λ { (inl p) → cong (fst E) (B.injective x p) ∙ pres1 (snd E)
         ; (inr p) → cong (fst E) (isInjective→isMono (compGroupHom B.E B.∂)
             B.injective {x = x} {y = pre a} (p ∙ cong (fst B.∂) correction))
            ∙ cong (fst F.E₄) (sym correction) ∙ killed })
      (small (fst B.E x))
      where
      E : GroupHom (π'Gr 6 (S₊∙ 3)) (π'Gr 8 (S₊∙ 5))
      E = compGroupHom B.E F.E₄

    composition : Tests.BoundaryTest → Tests.CompositionTest
    composition small = JamesExchange.composition (zero small) q

    fourth-stem : Tests.BoundaryTest → isContr (π' 11 (S₊∙ 7))
    fourth-stem small = Tests.vanishing small (composition small)

    bound : R.TwoCosets → Bound 15 (π' 10 (S₊∙ 3))
      → Tests.BoundaryTest → Bound 120 (π' 14 (S₊∙ 7))
    bound two lower small = R.On.bound-from-three q two s lower small (composition small)

-- Interfaces for combining the correction argument with the third stem.
precompose : π' 6 (S₊∙ 3) → π' 7 (S₊∙ 3)
precompose = pre

suspend-product : (u : π' 6 (S₊∙ 3)) →
  fst S.byEta (fst S.first u) ≡ fst E₃ (precompose u)
suspend-product = natural

product-order : (u : Map) → ·π' 7 (fst S.byEta ST.∣ u ∣₂) (fst S.byEta ST.∣ u ∣₂) ≡ 1π' 8
product-order = twice
