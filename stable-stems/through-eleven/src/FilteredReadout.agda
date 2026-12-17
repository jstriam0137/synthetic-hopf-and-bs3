{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FilteredReadout where

private
  module CellCompression where
    -- Work with free maps in order to change charts at each attachment.
    -- Precomposing with a degree-two map is explicit, so the argument
    -- also controls a chosen composite out of the filtered space.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
    open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Susp using (Susp^')
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; module BM; Through)
    open import StemSeven.CircleExponents using (Exponent)
    open import StemSeven.PairCollapse using (inc; module Under)
    open import HigherStems.ScalarComposition using (degree; source-degree)
    open import SuspendedDouble using (Null; from-class; pre; replace)

    d = degree 21 2
    repeat : ℕ → S₊ 22 → S₊ 22
    repeat zero = idfun _
    repeat (suc n) = fst d ∘ repeat n

    Test : {A : Type₀} → ℕ → (A → S₊ 12) → Type₀
    Test {A} n f = (x : S₊ 22 → A) → Null (f ∘ x ∘ repeat n)

    abstract
      kill : {Y : Pointed₀} → isConnected 2 (typ Y) → Exponent 2 (π'Gr 21 Y) →
        (x : S₊ 22 → typ Y) (b : typ Y) → T.∥ x ∘ fst d ≡ (λ _ → b) ∥₁
      kill {Y} c e x b = Tr.rec T.squash₁ (λ p →
        T.map (λ { (v , q) → funExt (λ z → q z ∙ sym (q (ptSn 22)) ∙ p) })
          (point x)) (fst (isConnectedPath 1 c (x (fst d (ptSn 22))) b))
        where
        point : (u : S₊ 22 → typ Y) → Null (u ∘ fst d)
        point u = Tr.rec T.squash₁ (λ p →
          from-class {Y = Y} ((u , p) ∘∙ d) (source-degree {Y} 21 2 (u , p) ∙ e ∣ u , p ∣₂))
          (fst (isConnectedPath 1 c (u (ptSn 22)) (pt Y)))

      carry : {A B : Type₀} (i : A → B) →
        isConnected 3 A → isConnectedFun 4 i →
        {Y : Pointed₀} → P.cofib (up 10 i) ≃ typ Y → isConnected 2 (typ Y) →
        Exponent 2 (π'Gr 21 Y) → (n : ℕ) (f : Susp^' 10 B → S₊ 12) →
        Test n (f ∘ up 10 i) → Test (suc n) f
      carry i ca ci {Y} e c ex n f low x =
        T.rec T.squash₁ (λ { (z , h) →
          replace (λ t → cong f (sym (funExt⁻ h (repeat n t)))) (low z) })
          (Pull.factor e (x ∘ fst d) (kill {Y} c ex (fst e ∘ inc (up 10 i) ∘ x) (fst e (P.inl tt))))
        where
        module Pull = BM 12 13 22 (up 10 i) (c-up 10 3 ca) (cf-up 10 4 i ci) (2 , refl)

      cell : {A : Type₀} {m : ℕ} (a : S₊ (suc m) → A) →
        isConnected 3 A → isConnectedFun 4 (inc a) →
        Exponent 2 (π'Gr 21 (S₊∙ (12 + m))) → (n : ℕ) (f : Susp^' 10 (P.cofib a) → S₊ 12) →
        Test n (f ∘ up 10 (inc a)) → Test (suc n) f
      cell {m = m} a ca ci = carry (inc a) ca ci {S₊∙ (12 + m)} (quotient 10 (inc a) (Under.sphere a))
        (isConnectedSubtr' (11 + m) 2 (sphereConnected (12 + m)))

    -- Vanishing on the lower stage produces a map on the quotient.
    abstract
      factor : {A B C D : Type₀} (i : A → B) (e : P.cofib i ≃ C)
        (f : B → D) → Null (f ∘ i) → T.∥ Σ[ g ∈ (C → D) ] ((x : B) → f x ≡ g (fst e (P.inr x))) ∥₁
      factor {B = B} {D = D} i e f = T.map (λ { (b , p) →
        extend b p ∘ invEq e , λ x → cong (extend b p) (sym (retEq e (P.inr x))) })
        where
        extend : (b : D) → ((a : _) → f (i a) ≡ b) → P.cofib i → D
        extend b p (P.inl tt) = b
        extend b p (P.inr x) = f x
        extend b p (P.push a j) = p a (~ j)

    abstract
      connected-cell : {A : Type₀} {m : ℕ} (a : S₊ (3 + m) → A) → isConnectedFun 4 (inc a)
      connected-cell {m = m} a = inrConnected 4 (λ _ → tt) a
        (isConnected→isConnectedFun 4 (isConnectedSubtr' m 4 (sphereConnected (3 + m))))

      next : {A : Type₀} {m : ℕ} (a : S₊ (3 + m) → A) → isConnected 3 A → isConnected 3 (P.cofib a)
      next a ca = isConnectedFun→isConnected 3 (isConnectedFunCancel (inc a) (λ _ → tt) 2
        (isConnectedFunSubtr 2 2 _ (connected-cell a)) (isConnected→isConnectedFun 3 ca))

private
  module HopfComposite where
    -- The marked relation kills every composite of the same dimensions.
    -- First vary the outside map, then the inside map.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (invEq)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Int.Base using (pos; ℤ)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
    open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'∘∙Hom)
    open import Cubical.Algebra.Group.Base using (Group₀)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInKer)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StableStems.SeventhRange using () renaming (projection to σ)
    open import StableStems.Third using (third-stem; third-stem-at-one)
    open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
    open import LowProducts using (ν)
    open import TenthSuspensions using (A)
    open import SuspendedDouble using (Null; from-class)
    import StemSeven.EtaPre as Pre
    import MarkedNullHopf as Mark
    import NullHopf as H

    private
      module Cyclic {X Y : Group₀} (n : ℕ) (e : GroupEquiv (ℤGroup/ suc n) X) (f : GroupHom X Y) where
        module C = Chart n X e
        abstract
          vanishes : isInKer f C.generator → (x : fst X) → isInKer f x
          vanishes h x = cong (fst f) (sym (C.generates x)) ∙ homPresℤ· f C.generator k
            ∙ cong (k ℤ[ Y ]·_) h ∙ rUnitℤ· Y k
            where
            k : ℤ
            k = pos (fst (invEq (fst e) x))

      pre = Pre.With.At.by (σ 5) (S₊∙ 12)
      abstract
        first : (x : fst (π'Gr 14 (S₊∙ 12))) → isInKer pre x
        first = Cyclic.vanishes 23 (third-stem 7) pre
          (cong (fst pre) (third-stem-at-one 7) ∙ H.other-order Mark.full)

        second : (f : S₊∙ 15 →∙ S₊∙ 12) (x : fst (π'Gr 21 (S₊∙ 15))) → isInKer (π'∘∙Hom 21 f) x
        second f = Cyclic.vanishes 239 (seventh-stem 6) (π'∘∙Hom 21 f)
          (cong (fst (π'∘∙Hom 21 f)) (seventh-stem-at-one 6) ∙ first ∣ f ∣₂)

    abstract
      compose : (f : S₊ 15 → S₊ 12) (x : S₊ 22 → S₊ 15) → Null (f ∘ x)
      compose f x = Tr.rec T.squash₁ (λ p → Tr.rec T.squash₁ (λ q →
        from-class {X = S₊∙ 22} {Y = S₊∙ 12} ((f , p) ∘∙ (x , q)) (second (f , p) ∣ x , q ∣₂))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 14 (sphereConnected 15)) (x (ptSn 22)) (ptSn 15))))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 11 (sphereConnected 12)) (f (ptSn 15)) (ptSn 12)))

-- After ten suspensions, the two lowest cells can be removed by
-- doubling the target twice. The next cell contributes only a
-- composite of a stem-three class and a stem-seven class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp^')
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; module BM; Through)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.PairCollapse using (inc; module Under; pair; collapse)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import SuspendedDouble using (Null; from-class; pre; replace)
open import StemSeven.EnhancedChain using (Enhanced)
open CellCompression using (d; repeat; Test; cell; carry; next; connected-cell; factor)
open import PostDouble using (double; on₁₃; on₁₄; on₂₂)
open import SmallTorsion using (module Powers)
open import TenthSuspensions using (A)
open import StemThree.TwoPrimaryReadout using (multiply)
open import NineJamesRange using (pow2)

private
  D = fst double
  Y = S₊∙ 12
  abstract
    fold : (n : ℕ) → Exponent 2 (π'Gr n Y) →
      ((x : fst (π'Gr n Y)) → fst (π'∘∙Hom n double) x ≡ pos 2 ℤ[ π'Gr n Y ]· x) →
      (f : S₊ (suc n) → S₊ 12) → Null (D ∘ f)
    fold n e a f = Tr.rec T.squash₁ (λ p →
      from-class {X = S₊∙ (suc n)} {Y = Y} (double ∘∙ (f , p)) (a ∣ f , p ∣₂ ∙ e ∣ f , p ∣₂))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 11 (sphereConnected 12)) (f (ptSn (suc n))) (ptSn 12)))

    -- The k source doublings and two target doublings act as 2^(k+2).
    scaled : (k : ℕ) (u : S₊∙ 22 →∙ Y) → Null (D ∘ D ∘ fst u ∘ repeat k) →
      pos (pow2 (suc (suc k))) ℤ[ A 12 ]· ∣ u ∣₂ ≡ 1π' 22
    scaled zero u h = multiply (A 12) ∣ u ∣₂ 2 2
      ∙ cong (pos 2 ℤ[ A 12 ]·_) (sym (on₂₂ ∣ u ∣₂))
      ∙ sym (on₂₂ ∣ double ∘∙ u ∣₂)
      ∙ SuspendedDouble.to-class (double ∘∙ (double ∘∙ u)) (isConnectedSubtr 3 10 (sphereConnected 12)) h
    scaled (suc k) u h = cong (λ j → pos j ℤ[ A 12 ]· ∣ u ∣₂) (·-comm 2 (pow2 (suc (suc k))))
      ∙ multiply (A 12) ∣ u ∣₂ (pow2 (suc (suc k))) 2
      ∙ cong (pos (pow2 (suc (suc k))) ℤ[ A 12 ]·_) (sym (source-degree 21 2 u))
      ∙ scaled k (u ∘∙ d) h

module On (e : Enhanced)
  (e₁ : Exponent 2 (π'Gr 12 Y)) (e₂ : Exponent 2 (π'Gr 13 Y))
  (e₆ : Exponent 2 (π'Gr 21 (S₊∙ 16))) (e₅ : Exponent 1 (π'Gr 21 (S₊∙ 17)))
  (e₄ : Exponent 1 (π'Gr 21 (S₊∙ 18))) (e₁₁ : Exponent 2 (π'Gr 21 (S₊∙ 21)))
  (moore : Exponent 2 (π'Gr 21 (P.cofib∙ (up 10 (collapse ∘ Enhanced.a₉ e))))) where

  open Enhanced e using (a₃; a₄; a₅; a₆; a₇; a₈; a₉; a₁₀)
  private
    X : Type₀ → Type₀
    X = Susp^' 10
    i = inc a₉ ∘ inc a₈
    u = collapse ∘ a₉
    c₃ = isConnectedSubtr 3 1 (sphereConnected 3)
    c₄ = next a₃ c₃
    c₅ = next a₄ c₄
    c₆ = next a₅ c₅
    c₇ = next a₆ c₆
    c₈ = next a₇ c₇
    c₁₀ = next a₉ (next a₈ c₈)
    ci = isConnectedComp (inc a₉) (inc a₈) 4 (connected-cell a₉) (connected-cell a₈)
    pair-eq = compEquiv (quotient 10 i (pair a₈ a₉))
      (invEquiv (quotient 10 u (idEquiv _)))
    cm = isConnectedCofib 0
      (isConnectedFunCancel' (up 10 u) (λ _ → tt) 1
        (isConnected→isConnectedFun 2 (isConnectedSubtr 2 18 (sphereConnected 19)))
        (isConnected→isConnectedFun 1 (isConnectedSubtr 1 19 (sphereConnected 19))))

    abstract
      low : (f : X (P.cofib a₃) → S₊ 12) → Null (D ∘ D ∘ f)
      low f = T.rec T.squash₁ (λ { (g , p) →
        replace (λ z → cong D (p z)) (pre (fst b ∘ inc (up 10 (inc a₃))) (fold 13 e₂ on₁₄ g)) })
        (factor (up 10 (inc a₃)) b (D ∘ f) (fold 12 e₁ on₁₃ (f ∘ up 10 (inc a₃))))
        where
        b : P.cofib (up 10 (inc a₃)) ≃ S₊ 14
        b = quotient 10 (inc a₃) (Under.sphere a₃)

      fifth : (f : X (P.cofib a₄) → S₊ 12) → Test 0 (D ∘ D ∘ f)
      fifth f x = T.rec T.squash₁ (λ { (g , p) →
        replace (p ∘ x) (HopfComposite.compose g (fst b ∘ inc (up 10 (inc a₄)) ∘ x)) })
        (factor (up 10 (inc a₄)) b (D ∘ D ∘ f) (low (f ∘ up 10 (inc a₄))))
        where
        b : P.cofib (up 10 (inc a₄)) ≃ S₊ 15
        b = quotient 10 (inc a₄) (Under.sphere a₄)

      sixth : (f : X (P.cofib a₅) → S₊ 12) → Test 1 (D ∘ D ∘ f)
      sixth f = cell a₅ c₅ (connected-cell a₅) e₆ 0 (D ∘ D ∘ f) (fifth (f ∘ up 10 (inc a₅)))

      seventh : (f : X (P.cofib a₆) → S₊ 12) → Test 2 (D ∘ D ∘ f)
      seventh f = cell a₆ c₆ (connected-cell a₆) (λ x → Powers.multiple (π'Gr 21 (S₊∙ 17)) x 2 1 (e₅ x)) 1 (D ∘ D ∘ f)
        (sixth (f ∘ up 10 (inc a₆)))

      eighth : (f : X (P.cofib a₇) → S₊ 12) → Test 3 (D ∘ D ∘ f)
      eighth f = cell a₇ c₇ (connected-cell a₇) (λ x → Powers.multiple (π'Gr 21 (S₊∙ 18)) x 2 1 (e₄ x)) 2 (D ∘ D ∘ f)
        (seventh (f ∘ up 10 (inc a₇)))

      tenth : (f : X (P.cofib a₉) → S₊ 12) → Test 4 (D ∘ D ∘ f)
      tenth f = carry i c₈ ci {P.cofib∙ (up 10 u)} pair-eq cm moore 3 (D ∘ D ∘ f) (eighth (f ∘ up 10 i))

  abstract
    eleventh : (f : X (P.cofib a₁₀) → S₊ 12) → Test 5 (D ∘ D ∘ f)
    eleventh f = cell a₁₀ c₁₀ (connected-cell a₁₀) e₁₁ 4 (D ∘ D ∘ f) (tenth (f ∘ up 10 (inc a₁₀)))

    readout : (f : X (P.cofib a₁₀) → S₊ 12) (x : S₊ 22 → X (P.cofib a₁₀))
      (v : S₊∙ 22 →∙ Y) → fst v ≡ f ∘ x → pos (pow2 7) ℤ[ A 12 ]· ∣ v ∣₂ ≡ 1π' 22
    readout f x v h = scaled 5 v
      (replace (λ z → cong (D ∘ D) (funExt⁻ h (repeat 5 z))) (eleventh f x))
