{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CellImage where

-- Bound the image of a map on π₁₇ by filtering its source after
-- seven suspensions. All lifting choices stay under truncation.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-comm; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; Susp∙; north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension; kernel-read)
open import StemSeven.PairCollapse using (inc; module Under)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; module BM)
open import SuspendedClasses using (pointed)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableSecond using (second-stem)
open import MarkedSixth using (sixth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.NineRunLift as Lift7
import BottomTen

Σ⁷ : Type₀ → Pointed₀
Σ⁷ X = Susp∙ (Susp^' 6 X)

Y = S₊∙ 9
A₉ = π'Gr 16 Y

Control : {X : Type₀} → ℕ → (X → fst A₉) → Type₀
Control {X} m h = ImageBound m h × ((x : X) → pos m ℤ[ A₉ ]· h x ≡ 1π' 17)

abstract
  prop : {X : Type₀} (m : ℕ) (h : X → fst A₉) → isProp (Control m h)
  prop m h = isProp× (isPropImageBound m h) (isPropΠ λ _ → ST.squash₂ _ _)

  restrict : {X Z : Type₀} {m : ℕ} (f : X → fst A₉) (g : Z → fst A₉) →
    ((x : X) → T.∥ Σ[ z ∈ Z ] g z ≡ f x ∥₁) → Control m g → Control m f
  restrict {m = m} f g cover (size , kill) = image-via f g cover size ,
    λ x → T.rec (ST.squash₂ _ _) (λ { (z , p) →
      cong (pos m ℤ[ A₉ ]·_) (sym p) ∙ kill z }) (cover x)

Size : {A : Pointed₀} → ℕ → (A →∙ Y) → Type₀
Size m f = Control m (fst (π'∘∙Hom 16 f))

private
  abstract
    connected : isConnected 3 (typ Y)
    connected = isConnectedSubtr 3 7 (sphereConnected 9)

    one : {A : Type₀} → isContr A → Bound 1 A
    one c _ g = T.∣ (λ _ → fzero) , (λ i j _ → isContr→isProp c (g i) (g j)) ∣₁

  module Step (r : ℕ) {A B : Pointed₀} (i : A →∙ B)
    (ca : isConnected 11 (typ A)) (ci : isConnectedFun (10 + suc r) (fst i))
    (e : P.cofib (fst i) ≃ S₊ (10 + suc r)) (f : B →∙ Y) where
    private
      module M = BM 10 (10 + r) 17 (fst i) ca ci (suc (suc r) , cong (λ n → suc (suc n)) (+-comm r 18))
      S = S₊∙ (10 + suc r)
      q = fst e ∘ inc (fst i)
      c = isConnectedSubtr' (10 + r) 2 (sphereConnected (10 + suc r))
      h = π'∘∙Hom 16 f
      g = π'∘∙Hom 16 (f ∘∙ i)

      module At (b : q (pt B) ≡ pt S) where
        proj : B →∙ S
        proj = q , b
        p = π'∘∙Hom 16 proj
        abstract
          lift : (x : π' 17 B) → isInKer p x → isInIm g (fst h x)
          lift = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ u z →
            T.rec T.squash₁ (λ { (v , t) → Tr.rec T.squash₁ (λ a →
              T.∣ ∣ v , a ∣₂ , pointed connected ((f ∘∙ i) ∘∙ (v , a)) (f ∘∙ u)
                (cong (fst f ∘_) t) ∣₁)
              (fst (isConnectedPath 1 (isConnectedSubtr 2 9 ca) (v (ptSn 17)) (pt A))) })
              (M.factor e (fst u) (Tr.rec T.squash₁ (λ a → T.map
                (λ v → cong fst v ∙ funExt (λ _ → a))
                (Iso.fun (ST.PathIdTrunc₀Iso {a = proj ∘∙ u} {b = const∙ _ S}) z))
                (fst (isConnectedPath 1 c (pt S) (fst e (P.inl tt))))))

          bound : {m n : ℕ} → Bound m (π' 17 S) × Exponent m (π'Gr 16 S) → Size n (f ∘∙ i) → Size (m · n) f
          bound {m} {n} (size , kill) (small , zero) =
            extension h p {m = m} {n = n} (λ l w → size l (fst p ∘ w))
              (image-via (kernel-read h p) (fst g) (λ { (x , z) → lift x z }) small) ,
            λ x → T.rec (ST.squash₂ _ _) (λ { (w , t) →
              cong (λ k → pos k ℤ[ A₉ ]· fst h x) (·-comm m n)
              ∙ multiply A₉ (fst h x) n m
              ∙ cong (pos n ℤ[ A₉ ]·_) (sym (homPresℤ· h x (pos m)) ∙ sym t)
              ∙ zero w })
              (lift (pos m ℤ[ π'Gr 16 B ]· x) (homPresℤ· p x (pos m) ∙ kill (fst p x)))

    abstract
      bound : {m n : ℕ} → Bound m (π' 17 S) × Exponent m (π'Gr 16 S) → Size n (f ∘∙ i) → Size (m · n) f
      bound {m} {n} size small = Tr.rec (prop (m · n) (fst h)) (λ b → At.bound b size small)
        (fst (isConnectedPath 1 c (q (pt B)) (pt S)))

module Cell (r : ℕ) {X : Type₀} (a : S₊ (3 + r) → X) (c : isConnected 4 X) where
  i : Σ⁷ X →∙ Σ⁷ (P.cofib a)
  i = up 7 (inc a) , refl
  private
    module S = Step r i (c-up 7 4 c)
      (cf-up 7 (4 + r) (inc a)
        (inrConnected (4 + r) (λ _ → tt) a (isConnected→isConnectedFun _ (sphereConnected (3 + r)))))
      (quotient 7 (inc a) (Under.sphere a))
  open S public using (bound)

-- A seven-cell split after five suspensions is invisible to the
-- readout after two more. The cofiber of the inclusion is S¹²
-- there, and π₁₃(S⁸) vanishes.
open import StemSeven.NineRunExcision using (compose)
import StemSeven.NineRunSplit as Split
import StemSeven.NineRunShort as Short
import StemSeven.ThirdPrimary as Primary
open import Cubical.HITs.Susp using (suspFun; suspFunConst)

private
  abstract
    via : {A B : Pointed₀} {m : ℕ} (f : A →∙ Y) (g : B →∙ Y) (r : typ B → typ A) →
      fst f ∘ r ≡ fst g → isConnected 2 (typ A) → Size m f → Size m g
    via {A} {B} {m} f g r p c = restrict (fst (π'∘∙Hom 16 g)) (fst (π'∘∙Hom 16 f))
      (ST.elim (λ _ → isProp→isSet T.squash₁) λ u → Tr.rec T.squash₁ (λ a →
        T.∣ ∣ r ∘ fst u , a ∣₂ , pointed connected (f ∘∙ (r ∘ fst u , a)) (g ∘∙ u)
          (cong (_∘ fst u) p) ∣₁)
        (fst (isConnectedPath 1 c (r (fst u (ptSn 17))) (pt A))))

    extend : {A : Type₀} (a : S₊ 4 → A) → isConnected 4 A → isConnected 4 (P.cofib a)
    extend a c = isConnectedCofib 2 (isConnectedFunCancel' a (λ _ → tt) 3
      (isConnected→isConnectedFun 4 c)
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 2 (sphereConnected 4))))

module On (e : Enhanced) where
  open Enhanced e
  open Lift7.On e using (X₄; X₆; X₇; X₈; c₄; c₆; c₇)
  private
    module C₄ = Cell 0 a₃ (sphereConnected 3)
    module C₅ = Cell 1 a₄ c₄
    module C₆ = Cell 2 a₅ (extend a₄ c₄)
    module C₈ = Cell 4 a₇ c₇
    module R = Split.Cell a₆
    module K = Split.For R.i (quotient 5 (inc a₆) (Under.sphere a₆))

  abstract
    four : (f : Σ⁷ X₄ →∙ Y) → Size 4 f
    four f = C₄.bound f {2} {2} (Chart.bound 1 _ (sixth-stem 3) , Chart.period 1 _ (sixth-stem 3))
      (BottomTen.bound (f ∘∙ C₄.i) , BottomTen.twice (f ∘∙ C₄.i))

    six : (f : Σ⁷ X₆ →∙ Y) → Size 4 f
    six f = C₆.bound f {1} {4} (one (fourth-stem 7) , λ _ → isContr→isProp (fourth-stem 7) _ _)
      (C₅.bound (f ∘∙ C₆.i) {1} {4} (one (fifth-stem 5) , λ _ → isContr→isProp (fifth-stem 5) _ _) (four ((f ∘∙ C₆.i) ∘∙ C₅.i)))

    split : R.Split
    split = T.rec T.squash₁ (λ h → R.split north (cong (up 3) h
      ∙ cong (up 2) (suspFunConst north) ∙ cong suspFun (suspFunConst north) ∙ suspFunConst north))
      (Short.split Primary.covers e)

    seven : (g : Susp^' 5 X₇ → S₊ 7) → Size {A = Σ⁷ X₇} 4 (up 2 g , refl)
    seven g = T.rec (prop 4 (fst (π'∘∙Hom {A = Σ⁷ X₇} {B = Y} 16 (up 2 g , refl)))) (λ { (r , p) →
      T.rec (prop 4 (fst (π'∘∙Hom {A = Σ⁷ X₇} {B = Y} 16 (up 2 g , refl)))) (λ q → via {Σ⁷ X₆} {Σ⁷ X₇}
        (up 2 (g ∘ R.i) , refl) (up 2 g , refl) (up 2 r)
        (sym (compose 2 (g ∘ R.i) r) ∙ sym (cong suspFun q))
        (isConnectedSubtr 2 9 (c-up 7 4 c₆)) (six (up 2 (g ∘ R.i) , refl)))
        (K.compare (fifth-stem 1) g (g ∘ R.i ∘ r) (sym (cong (λ z → g ∘ R.i ∘ z) p))) }) split

    eight : (g : Susp^' 5 X₈ → S₊ 7) → Size {A = Σ⁷ X₈} 8 (up 2 g , refl)
    eight g = C₈.bound (up 2 g , refl) {2} {4} (Chart.bound 1 _ (second-stem 11) ,
      Chart.period 1 _ (second-stem 11))
      (via {Σ⁷ X₇} {Σ⁷ X₇} (up 2 (g ∘ u) , refl) ((up 2 g , refl) ∘∙ C₈.i)
        (λ x → x) (compose 2 g u) (isConnectedSubtr 2 9 (c-up 7 4 c₇)) (seven (g ∘ u)))
      where
      u : Susp^' 5 X₇ → Susp^' 5 X₈
      u = up 5 (inc a₇)
