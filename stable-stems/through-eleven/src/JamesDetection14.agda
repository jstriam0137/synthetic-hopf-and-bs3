{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesDetection14 where

-- A function to a 13-connected 14-type can be tested on a single
-- S¹⁴.  The two propagation lemmas below apply to the S⁷ base of
-- the octonionic fibration and the S⁴ base of the James model.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; invEq; secEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import StemSeven.JamesDimension using (Dimension; section-connectivity)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

private
  -- A based family is connected if the paths from the base section
  -- have the required connectivity.
  from-paths : {A : Type₀} (n : ℕ) (a : A) →
    ((x : A) → isConnected (suc n) (a ≡ x)) → isConnected (suc (suc n)) A
  from-paths n a paths = Tr.∣ a ∣ₕ ,
    Tr.elim (λ _ → isOfHLevelPath (suc (suc n)) (Tr.isOfHLevelTrunc _) _ _)
      (λ x → Iso.inv (Tr.PathIdTruncIso (suc n)) (fst (paths x)))

  propagate : (d : ℕ) {A : Type₀} (a : A) → isConnected 2 A →
    Dimension d A → (F : A → Type₀) → isConnected (suc d) (F a) → T.∥ ((x : A) → F x) ∥₁
  propagate d a ca dim F p = dim F (λ x → T.rec isPropIsContr
    (λ e → subst (λ y → isConnected (suc d) (F y)) e p)
    (Dim.inhabited (isConnectedPath 1 ca a x)))

  constant : {A B : Type₀} (n : ℕ) (a : A) →
    isConnected (suc n) A → isOfHLevel (suc n) B → (f : A → B) → (x : A) → f x ≡ f a
  constant n a ca level f = Iso.inv
    (elim.isIsoPrecompose (λ (_ : Unit) → a) n
      (λ x → (f x ≡ f a) , isOfHLevelPath' n level _ _)
      (isConnectedPoint n ca a)) (λ _ → refl)

module Test {Y : Type₀} (cy : isConnected 15 Y) (ly : isOfHLevel 16 Y) (y : Y) where
  Null : {A : Type₀} → (A → Y) → Type₀
  Null {A} f = (a : A) → f a ≡ y

  private
    paths : (z : Y) → isConnected 14 (z ≡ y)
    paths z = isConnectedPath 14 cy z y

    height : (z : Y) → isOfHLevel 15 (z ≡ y)
    height z = isOfHLevelPath' 15 ly z y

    -- For a 14-connected fibre the paths between two nullhomotopies
    -- are determined by evaluation at a single point.
    high : {Z : Type₀} → isConnected 15 Z → (f : Z → Y) → Null f → isConnected 8 (Null f)
    high {Z} cz f h = T.rec isPropIsContr choose (Dim.inhabited (isConnectedSubtr 1 14 cz))
      where
      choose : Z → isConnected 8 (Null f)
      choose z = from-paths 6 h (λ g → isConnectedRetract 7 funExt⁻ funExt (λ _ → refl)
        (isConnectedRetractFromIso 7
          (elim.isIsoPrecompose (λ (_ : Unit) → z) 14
            (λ t → (h t ≡ g t) , isOfHLevelPath' 14 (height (f t)) _ _)
            (isConnectedPoint 14 cz z))
          (isConnectedRetract 7 (λ f → f tt) (λ p _ → p) (λ _ → refl)
            (isConnectedSubtr 7 6 (isConnectedPath 13 (paths (f z)) _ _)))))

    -- For ΩS⁸ the paths between nullhomotopies are already
    -- determined on S⁷ by Freudenthal.
    loops : (f : typ (Ω (S₊∙ 8)) → Y) → Null f → isConnected 5 (Null f)
    loops f h = from-paths 3 h (λ g → isConnectedRetract 4 funExt⁻ funExt (λ _ → refl)
      (isConnectedRetractFromIso 4
        (elim.isIsoPrecompose unit 14 (λ t →
          (h t ≡ g t) , isOfHLevelPath' 14 (height (f t)) _ _) conn)
        (section-connectivity 7 (Dim.sphere 7) 4 (λ t → h (unit t) ≡ g (unit t))
          (λ t → isConnectedSubtr 11 2 (isConnectedPath 13 (paths (f (unit t))) _ _)))))
      where
      unit : S₊ 7 → typ (Ω (S₊∙ 8))
      unit = fst (toSuspPointed (S₊∙ 7))
      conn : isConnectedFun 14 unit
      conn = isConnectedσ 6 {A = S₊∙ 7} (sphereConnected 7)

  abstract
    product : (f : S₊ 4 → typ (Ω (S₊∙ 8)) → Y) → Null (f (pt (S₊∙ 4))) →
      T.∥ ((x : S₊ 4) → Null (f x)) ∥₁
    product f h = propagate 4 (pt (S₊∙ 4)) (isConnectedSubtr 2 3 (sphereConnected 4))
      (Dim.sphere 4) (λ x → Null (f x)) (loops _ h)

    family : {A B : Type₀} (p : A → B) (b : B) → B ≃ S₊ 7 →
      isConnected 15 (fiber p b) → (f : A → Y) → ((v : fiber p b) → f (fst v) ≡ y) →
      T.∥ Null f ∥₁
    family p b e c f h = T.map (λ g a → g (p a) (a , refl))
      (propagate 7 b (isConnectedRetractFromIso 2 (equivToIso e)
        (isConnectedSubtr 2 6 (sphereConnected 7))) (Dim.along-equiv (invEquiv e) (Dim.sphere 7))
        (λ x → (v : fiber p x) → f (fst v) ≡ y) (high c (λ v → f (fst v)) h))

  module Cone {A B : Type₀} (u : A → B) (a : A)
              (f : P.cofib u → Y) (h : (b : B) → f (P.inr b) ≡ y) where
    private
      seam : A → f (P.inl tt) ≡ y
      seam x = cong f (P.push x) ∙ h (u x)

      fillCone : ((x : A) → seam a ≡ seam x) → Null f
      fillCone paths (P.inl tt) = seam a
      fillCone paths (P.inr b) = h b
      fillCone paths (P.push x i) = (paths x ◁ square) i
        where
        square : PathP (λ j → f (P.push x j) ≡ y) (seam x) (h (u x))
        square j = compPath-filler' (cong f (P.push x)) (h (u x)) (~ j)

    abstract
      low : Dimension 12 A → T.∥ Null f ∥₁
      low dim = T.map fillCone (dim (λ x → seam a ≡ seam x)
        (λ x → isConnectedPath 13 (paths (f (P.inl tt))) _ _))

      high-cell : isConnected 15 A → Null f
      high-cell conn = fillCone (λ x → sym (constant 14 a conn (height _) seam x))

open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Data.Sigma using (_×_; fiberProjIso)
open import HopfKernel.AttachmentKernel using (post-surjective)

-- If every test vanishes upon restriction to c only when it already
-- vanished on D, apply it to the quotient by c.  The 14-truncation
-- of the quotient is contractible, so c is onto in the first degree.
module Detect (D : Pointed₀) (d : isConnected 15 (typ D)) (c : S₊∙ 14 →∙ D) where
  Q = P.cofib (fst c)
  Y = Tr.hLevelTrunc 16 Q
  y : Y
  y = Tr.∣ P.inl tt ∣ₕ

  test : typ D → Y
  test v = Tr.∣ P.inr v ∣ₕ

  restriction : (x : S₊ 14) → test (fst c x) ≡ y
  restriction x = cong Tr.∣_∣ₕ (sym (P.push x))

  height : isOfHLevel 16 Y
  height = Tr.isOfHLevelTrunc 16

  abstract
    connected : isConnected 15 Y
    connected = isOfHLevelRetractFromIso 0 (invIso (Tr.truncOfTruncIso 15 1))
      (isConnectedCofib 13 {f = fst c} (isConnectedFunCancel' (fst c) (λ _ → tt) 14
        (isConnected→isConnectedFun 15 d)
        (isConnected→isConnectedFun 14 (isConnectedSubtr 14 1 (sphereConnected 14)))))

  module Check = Test connected height y

  private
    terminal : S₊ 14 → Unit
    terminal _ = tt
    module BM = BlakersMassey□ terminal (fst c) 14 1
      (isConnected→isConnectedFun 15 (sphereConnected 14))
      (isConnectedFunCancel' (fst c) (λ _ → tt) 2
        (isConnected→isConnectedFun 3 (isConnectedSubtr 3 12 d))
        (isConnected→isConnectedFun 2 (isConnectedSubtr 2 13 (sphereConnected 14))))

    Pull = Σ (Unit × typ D) BM.PushoutPath×
    forget : Pull → typ D
    forget ((tt , x) , _) = x

    -- The fibre of the projection from the Blakers–Massey pullback
    -- consists of paths in the quotient.
    project : isConnected 16 Q → isConnectedFun 15 forget
    project conn = isConnectedComp snd fst 15
      (isEquiv→isConnected snd (isoToIsEquiv (iso snd (tt ,_) (λ _ → refl) (λ _ → refl))) 15)
      (λ x → isConnectedRetractFromIso 15
        (invIso (fiberProjIso (Unit × typ D) BM.PushoutPath× x))
        (isConnectedPath 15 conn _ _))

    abstract
      fills : Check.Null test → isConnected 16 Q
      fills h = y , Tr.elim (λ z → isOfHLevelPath 16 height y z) (λ z → sym (all z))
        where
        all : (z : Q) → Tr.∣ z ∣ₕ ≡ y
        all = Check.Cone.high-cell (fst c) (pt (S₊∙ 14)) Tr.∣_∣ₕ h (sphereConnected 14)

  abstract
    connected-map : T.∥ Check.Null test ∥₁ → isConnectedFun 15 (fst c)
    connected-map h = isConnectedComp forget BM.toPullback 15
      (project (T.rec isPropIsContr fills h))
      BM.isConnected-toPullback

    onto : T.∥ Check.Null test ∥₁ → isSurjective (π'∘∙Hom 13 c)
    onto h = post-surjective 13 c (connected-map h)
