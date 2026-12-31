{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenJamesObstruction where

-- For a sufficiently connected enlargement of S¹⁸, killing the
-- square on the suspension forces a new class outside the
-- suspension image in the next degree.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T

private module InterchangeOnJoin where
  -- A square with nontrivial interchange on S¹⁸ × S¹⁸ can be
  -- detected by a map on the self-join, even after attaching a
  -- high cell to S¹⁸. The detecting map need not preserve a point.
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
  open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
  open import Cubical.Data.Empty using (⊥; isProp⊥)
  open import Cubical.HITs.Sn using (S₊; sphereConnected)
  import Cubical.HITs.Join as J
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected
  open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
  open import EvenSquareNorm using (Zero)
  open import EighteenInterchange using (P; X; swap)
  open import InterchangeTruncation using (V; Z; z; base; witness)
  import CofibreRestriction as R

  A = typ X
  b = pt X
  AA = J.join A A

  pair : {G : Type} (f : A → G) (d : J.join G G → Z) → P → d (J.inl (f b)) ≡ d (J.inl (f b))
  pair f d (x , y) = ((p b b ∙ sym (p x b)) ∙ p x y) ∙ sym (p b y)
    where
    p : (x y : A) → d (J.inl (f x)) ≡ d (J.inr (f y))
    p x y = cong d (J.push (f x) (f y))

  private
    module Via (v : P → V) where
      write : AA → Z
      write (J.inl x) = z
      write (J.inr y) = z
      write (J.push x y j) = v (x , y) j

      abstract
        edge : (f : A → V) → T.∥ f ≡ (λ _ → refl) ∥₁
        edge f = inhabited (isConnectedPath 1 (R.sphere 2 18
          (isConnectedPath 20 (isConnectedSubtr 21 16 base) z z)) _ _)

        match : T.∥ pair (idfun A) write ≡ v ∥₁
        match = T.rec T.squash₁ (λ r → T.map (compare r) (edge (λ y → v (b , y))))
          (edge (λ x → v (x , b)))
          where
          compare : Path (A → V) (λ x → v (x , b)) (λ _ → refl) →
            Path (A → V) (λ y → v (b , y)) (λ _ → refl) → pair (idfun A) write ≡ v
          compare r l = funExt λ { (x , y) →
            (λ j → ((r j b ∙ sym (r j x)) ∙ v (x , y)) ∙ sym (l j y))
            ∙ sym (rUnit _) ∙ cong (_∙ v (x , y)) (sym (rUnit refl)) ∙ sym (lUnit _) }

    Test : (AA → Z) → Type
    Test d = T.∥ Zero swap (pair (idfun A) d) refl ∥₁

    abstract
      impossible : ((d : AA → Z) → Test d) → ⊥
      impossible always = T.rec isProp⊥ (λ r → T.rec isProp⊥
        (λ h → snd witness (subst (λ v → Zero swap v refl) r h)) (always (Via.write (fst witness))))
        (Via.match (fst witness))

  module Along {G : Type} (f : A → G) (high : isConnectedFun 37 f) (c : isConnected 3 G) where
    private
      first : AA → J.join G A
      first = J.join→ f (idfun A)
      second : J.join G A → J.join G G
      second = J.join-commFun ∘ J.join→ f (idfun G) ∘ J.join-commFun
      both = second ∘ first

      abstract
        wide : isConnectedFun 40 both
        wide = isConnectedComp second first 40
          (isConnectedComp J.join-commFun (J.join→ f (idfun G) ∘ J.join-commFun) 40
            (isEquiv→isConnected _ (isoToIsEquiv J.join-comm) _)
            (isConnectedComp (J.join→ f (idfun G)) J.join-commFun 40
              (joinConnected 37 3 high c) (isEquiv→isConnected _ (isoToIsEquiv J.join-comm) _)))
          (joinConnected 37 3 high (isConnectedSubtr 3 16 (sphereConnected 18)))

    abstract
      obstruct : ((g : J.join G G → Z) → T.∥ Zero swap (pair f g) refl ∥₁) → ⊥
      obstruct test = impossible (λ d → subst Test (Iso.sec e d) (test (Iso.inv e d)))
        where
        e : Iso (J.join G G → Z) (AA → Z)
        e = elim.isIsoPrecompose both 40 (λ _ → Z , Tr.isOfHLevelTrunc 40) wide

private module SingleLetterTest where
  -- If all classes in the next degree desuspend, a function
  -- that kills single letters kills every spherical family of loops.
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
  open import Cubical.HITs.Susp using (north; south; merid; Susp∙; toSusp; toSuspPointed)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; bot□; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (isSurjective)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)

  module At (m : ℕ) (G : Pointed₀) (onto : isSurjective (suspMapπ'Hom {A = G} (suc m))) where
    U = Ω (Susp∙ (typ G))
    A = S₊ (suc m)
    W = S₊∙ (suc (suc m))
    private
      e = botᵣIso {A = G} (suc (suc m))
      Lifts : (W →∙ U) → Type
      Lifts u = Σ[ v ∈ (W →∙ G) ] toSuspPointed G ∘∙ v ≡ u

      abstract
        lift-one : (u : W →∙ U) → T.∥ Lifts u ∥₁
        lift-one u = T.rec T.squash₁ (λ { (v , q) → step v q }) (onto ST.∣ Iso.fun e u ∣₂)
          where
          step : (v : ST.∥ W →∙ G ∥₂) → fst (suspMapπ'Hom (suc m)) v ≡ ST.∣ Iso.fun e u ∣₂ → T.∥ Lifts u ∥₁
          step = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
            λ v q → T.map (λ p → v , isoFunInjective e _ _ (sym (bot□ (suc m) v) ∙ p))
              (Iso.fun ST.PathIdTrunc₀Iso q)

    module For {V : Type} (h : typ U → V) (z : V) (one : (x : typ G) → h (toSusp G x) ≡ z) where
      private
        abstract
          vanishes : (u : W →∙ U) → T.∥ h ∘ fst u ≡ (λ _ → z) ∥₁
          vanishes u = T.map (λ { (v , p) → cong (λ f → h ∘ fst f) (sym p) ∙ funExt (one ∘ fst v) })
            (lift-one u)

        module With {C : Type} (i : Iso C A) (q : C → pt U ≡ pt U) where
          u : typ W → typ U
          u north = pt U
          u south = pt U
          u (merid x j) = q (Iso.inv i x) j

          Constant : (typ W → V) → Type
          Constant f = (s : A) → cong f (merid s) ≡ cong f (merid (ptSn (suc m)))

          abstract
            test : isConnected 3 (typ U) → T.∥ ((s : C) → cong h (q s) ≡ refl) ∥₁
            test c = T.rec T.squash₁ (λ d → T.map
              (result (subst Constant (sym d) (λ _ → refl)))
              (inhabited (isConnectedPath 1 (isConnectedPath 2 c _ _) _ _))) (vanishes (u , refl))
              where
              result : Constant (h ∘ u) → q (Iso.inv i (ptSn (suc m))) ≡ refl →
                (s : C) → cong h (q s) ≡ refl
              result k p s = cong (cong h ∘ q) (sym (Iso.ret i s)) ∙ k (Iso.fun i s) ∙ cong (cong h) p
      open With public using (test)

private module WhiteheadCommutation where
  -- Killing the Whitehead square makes the two suspended letters
  -- commute. Cancel the common prefix in the join description.
  open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; lUnit)
  open import Cubical.Foundations.Path using (compPathl-cancel)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere; invSphere²)
  open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
  open import Cubical.HITs.Susp using (toSusp; Susp∙; merid; suspFun∙)
  open import Cubical.Homotopy.Loopspace using (Ω→; Ω→∘; Ω→const; Ω→pres∙)
  import Cubical.HITs.SetTruncation as ST
  import WhiteheadDifference
  open ST using (∣_∣₂)

  module At (k : ℕ) {G : Pointed₀} (f : S₊∙ (suc k) →∙ G) where
    open WhiteheadDifference.At k
    u : Y →∙ Susp∙ (typ G)
    u = suspFun∙ (fst f)
    letter : S₊ n → _
    letter x = toSusp G (fst f x)
    Commutes = (x y : S₊ n) → letter x ∙ letter y ≡ letter y ∙ letter x
    private
      h = fst (Ω→ u)

      abstract
        one : (x : S₊ n) → h (σ x) ≡ letter x
        one x = sym (rUnit (cong (fst u) (σ x)))
          ∙ cong-∙ (fst u) (merid x) (sym (merid b))
          ∙ cong (λ z → merid (fst f x) ∙ sym (merid z)) (snd f)

        pair : (x y : S₊ n) → h (σ x ∙ σ y) ≡ letter x ∙ letter y
        pair x y = Ω→pres∙ u (σ x) (σ y) ∙ cong₂ _∙_ (one x) (one y)

        exchange : u ∘∙ W ≡ const∙ _ _ → (x y : S₊ n) →
          h (σ y ∙ σ (invSphere x)) ≡ h (σ (invSphere x) ∙ σ y)
        exchange t x y = sym (compPathl-cancel (sym (h c)) _)
          ∙ cong (sym (h c) ∙_) (sym (Ω→pres∙ u c _) ∙ lUnit _
            ∙ cong (_∙ h (word y (invSphere x))) (sym kill)
            ∙ sym (Ω→pres∙ u (fst w s) _) ∙ cong h (difference x y)
            ∙ Ω→pres∙ u c _) ∙ compPathl-cancel (sym (h c)) _
          where
          s : S₊ (n + n)
          s = x ⌣S y
          kill : h (fst w s) ≡ refl
          kill = sym (Ω→∘ u W (toSusp (S₊∙ (n + n)) s))
            ∙ cong (λ g → fst g (toSusp (S₊∙ (n + n)) s)) (cong Ω→ t ∙ Ω→const)

        commute : u ∘∙ W ≡ const∙ _ _ → Commutes
        commute t x y = cong (letter x ∙_) (sym (cong letter (invSphere² n y)))
          ∙ sym (pair x (invSphere (invSphere y))) ∙ exchange t (invSphere y) x
          ∙ pair (invSphere (invSphere y)) x ∙ cong (_∙ letter x) (cong letter (invSphere² n y))

    abstract
      turns : ∣ u ∘∙ W ∣₂ ≡ ∣ const∙ _ _ ∣₂ → T.∥ Commutes ∥₁
      turns p = T.map commute (Iso.fun ST.PathIdTrunc₀Iso p)

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
open import Cubical.HITs.Wedge using (⋁↪)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.HITs.Susp using (toSusp; Susp∙)
import Cubical.HITs.Join as J
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import InterchangeTruncation using (Z; base)
open import EighteenInterchange using (P; X; swap)
open import EvenSquareNorm using (Zero)
module J₀ = InterchangeOnJoin
import InterchangeReadout
import JamesJoinDetector

import WhiteheadDifference

open ST using (∣_∣₂)

private
  abstract
    split : {A B : Type} (g : A → B) {x y z t : A}
      (p : x ≡ y) (q : z ≡ y) (r : z ≡ t) (s : x ≡ t) →
      cong g (((p ∙ sym q) ∙ r) ∙ sym s) ≡
      ((cong g p ∙ sym (cong g q)) ∙ cong g r) ∙ sym (cong g s)
    split g p q r s = cong-∙ g ((p ∙ sym q) ∙ r) (sym s)
      ∙ cong (_∙ sym (cong g s)) (cong-∙ g (p ∙ sym q) r
        ∙ cong (_∙ cong g r) (cong-∙ g p (sym q)))

module At {G : Type} (f : S₊ 18 → G) (high : isConnectedFun 37 f) (c : isConnected 5 G) where
  B : Pointed₀
  B = G , f (pt X)
  module W = WhiteheadDifference.At 17
  private module Order = WhiteheadCommutation.At 17 {G = B} (f , refl)
  S = Susp∙ G
  U = Ω S
  E = suspMapπ'Hom {A = B} 36

  private
    module H = JamesJoinDetector.For B (isConnectedSubtr 2 3 c)
    F : S₊ 18 → S₊ 18 → typ U
    F x y = Order.letter y ∙ Order.letter x
    abstract
      loops : isConnected 5 (typ U)
      loops = isConnectedPath 5 (isConnectedSusp 5 c) _ _

      wide : isConnectedFun 40 (⋁↪ {A = X ⋀∙ X} {B = U})
      wide = isConnected⋁↪ {n = 35} {m = 3}
        (isConnectedRetractFromIso 37 (SphereSmashIso 18 18) (sphereConnected 36)) loops

    module Given (on : isSurjective E) (comm : Order.Commutes) (g : J.join G G → Z) where
      y = g (pt H.Y)
      V = y ≡ y
      h : typ U → V
      h = cong g ∘ fst H.read

      module D = InterchangeReadout.At X S (isConnectedSubtr 4 1 loops)
        (isConnectedPath 4 (isConnectedSubtr 5 32 base) y y) 40
        (isOfHLevelPath 40 (Tr.isOfHLevelTrunc 40) y y) wide h
      module L = SingleLetterTest.At 35 B on
      module T₀ = L.For h refl (λ x → cong (cong g) (H.one x))

      abstract
        vanishes : D.Test
        vanishes q = T₀.test (SphereSmashIso 18 18) q (isConnectedSubtr 3 2 loops)
      module Turn = D.On.Given vanishes F comm
      abstract
        compare : Turn.word ≡ J₀.pair f g
        compare = funExt λ { (x , z) → cong (cong g) (H.two (f z) (f x))
          ∙ split g (J.push (pt B) (pt B)) (J.push (f x) (pt B))
            (J.push (f x) (f z)) (J.push (pt B) (f z)) }

        clear : T.∥ Zero swap (J₀.pair f g) refl ∥₁
        clear = T.map (subst (λ w → Zero swap w refl) compare) Turn.clear

  abstract
    obstruction : ∣ Order.u ∘∙ W.W ∣₂ ≡ ∣ const∙ _ _ ∣₂ → isSurjective E → ⊥
    obstruction p on = T.rec isProp⊥
      (λ comm → J₀.Along.obstruct f high (isConnectedSubtr 3 2 c) (Given.clear on comm))
      (Order.turns p)
