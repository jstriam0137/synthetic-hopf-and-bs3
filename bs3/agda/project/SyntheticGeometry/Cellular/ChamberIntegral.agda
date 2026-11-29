{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.ChamberIntegral where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; if_then_else_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.SumFin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (Discrete; yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.ChamberCollection as CC
import SyntheticGeometry.Cellular.ChamberSlides as S
import SyntheticGeometry.Cellular.WeightFold as WF
import SyntheticGeometry.Cellular.ClosedIncidence as CI

private
  variable ℓF ℓE ℓX : Level

module Integral {F : Type ℓF} {E : Type ℓE} (decF : Discrete F) (decE : Discrete E)
  (side : F → S.Slot → E) (positive : F → Bool) (X : Pointed ℓX) where
  module Shape = S.Shape side positive
  module Calculus = Shape.Calculus decF decE X
  module W = WF.Sum X
  open Calculus using (Weight; Faces; Edges; put; oriented; zero-faces; edge-value; mark-edge; differential)
  open W using (zero-weight; plus; inverse; fold)

  total : (k : ℕ) → Fin k ≃ F → Faces → Weight
  total k en a = fold k (λ i → oriented (fst en i) (a (fst en i)))
  indicator : F → Weight → F → Weight
  indicator u w f q = if CC.test decF u f then w q else zero-weight q

  put-entry : (a : Faces) (u f : F) (w : Weight)
    → oriented f (put u w a f) ≡ plus (indicator u w f) (oriented f (a f))
  put-entry a u f w with decF u f
  ... | yes p = funExt λ q →
    cong (λ g → W.orient (positive f) (W.orient (positive g) (w q) ∙ a f q)) p
    ∙ W.orient-plus (positive f) (W.orient (positive f) (w q)) (a f q)
    ∙ cong (_∙ W.orient (positive f) (a f q)) (W.orient-involution (positive f) (w q))
  ... | no _ = sym (W.unitl (oriented f (a f)))

  total-put : (k : ℕ) (en : Fin k ≃ F) (a : Faces) (u : F) (w : Weight)
    → total k en (put u w a) ≡ plus w (total k en a)
  total-put k en a u w = cong (fold k) (funExt λ i → put-entry a u (fst en i) w)
    ∙ W.split k (λ i → indicator u w (fst en i)) (λ i → oriented (fst en i) (a (fst en i)))
    ∙ cong (λ v → plus v (total k en a)) (W.Index.sum-indicator decF k en u w)
  total-zero : (k : ℕ) (en : Fin k ≃ F) → total k en zero-faces ≡ zero-weight
  total-zero k en = W.zeroed k _ (λ i → funExt λ q → W.orient-zero (positive (fst en i)))
  total-single : (k : ℕ) (en : Fin k ≃ F) (u : F) (w : Weight)
    → total k en (put u w zero-faces) ≡ w
  total-single k en u w = total-put k en zero-faces u w
    ∙ cong (plus w) (total-zero k en) ∙ W.unitr w

  step : Edges → Faces → Faces
  step m a f = plus (differential m f) (a f)
  undo-put : (u : F) (w : Weight) (a : Faces) → put u w (put u (inverse w) a) ≡ a
  undo-put u w a = Calculus.put-sum u w (inverse w) a
    ∙ cong (λ v → put u v a) (W.invr w) ∙ Calculus.put-null u a
  pair-total : (k : ℕ) (en : Fin k ≃ F) (u v : F) (p : Shape.Pair u v) (w : Weight) (a : Faces)
    → total k en (step (mark-edge u v p w) a) ≡ total k en a
  pair-total k en u v p w a = cong (total k en)
    (cong (step (mark-edge u v p w)) (sym (undo-put v w a))
      ∙ sym (Calculus.slide u v p w (put v (inverse w) a)))
    ∙ total-put k en (put v (inverse w) a) u w
    ∙ cong (plus w) (total-put k en a v (inverse w))
    ∙ W.associate w (inverse w) (total k en a)
    ∙ cong (λ z → plus z (total k en a)) (W.invr w) ∙ W.unitl (total k en a)

  impulse : E → Weight → Edges
  impulse e w f q = if CC.test decE e f then w q else zero-weight q
  edge-involution : (j : S.Slot) (z : W.DoubleLoops) → edge-value j (edge-value j z) ≡ z
  edge-involution S.first _ = refl
  edge-involution S.last _ = refl
  edge-involution S.long _ = refl
  pair-impulse : (u v : F) (p : Shape.Pair u v) (w : Weight)
    → impulse (Shape.shared p) w ≡ mark-edge u v p
      (λ q → W.orient (positive u) (edge-value (Shape.position p) (w q)))
  pair-impulse u v p w = funExt λ e → funExt λ q → at e q
    where
    at : (e : E) (q : _) → impulse (Shape.shared p) w e q ≡ mark-edge u v p
      (λ q → W.orient (positive u) (edge-value (Shape.position p) (w q))) e q
    at e q with decE (Shape.shared p) e | decE e (Shape.shared p)
    ... | yes _ | yes _ = sym (cong (edge-value (Shape.position p))
      (W.orient-involution (positive u) (edge-value (Shape.position p) (w q)))
      ∙ edge-involution (Shape.position p) (w q))
    ... | yes p | no n = Empty.rec (n (sym p))
    ... | no n | yes p = Empty.rec (n (sym p))
    ... | no _ | no _ = refl
  impulse-total : CI.Closed side positive → (k : ℕ) (en : Fin k ≃ F) (e : E) (w : Weight) (a : Faces)
    → PT.∥ (total k en (step (impulse e w) a) ≡ total k en a) ∥₁
  impulse-total closed k en e w a = PT.map
    (λ { (u , v , p , r) → cong (λ m → total k en (step m a))
      (cong (λ e → impulse e w) (sym r) ∙ pair-impulse u v p w)
      ∙ pair-total k en u v p _ a }) (closed e)

  inverse-plus : (a b : Weight) → inverse (plus a b) ≡ plus (inverse a) (inverse b)
  inverse-plus a b = funExt λ q → W.orient-plus false (a q) (b q)
    where open import Cubical.Data.Bool using (false)
  differential-sum : (a b : Edges) (f : F)
    → differential (λ e → plus (a e) (b e)) f ≡ plus (differential a f) (differential b f)
  differential-sum a b f = cong₂ plus
    (W.medial (a (side f S.first)) (b (side f S.first)) (a (side f S.last)) (b (side f S.last)))
    (inverse-plus (a (side f S.long)) (b (side f S.long)))
    ∙ W.medial (plus (a (side f S.first)) (a (side f S.last)))
      (plus (b (side f S.first)) (b (side f S.last))) (inverse (a (side f S.long))) (inverse (b (side f S.long)))
  step-sum : (m n : Edges) (a : Faces) → step (λ e → plus (m e) (n e)) a ≡ step m (step n a)
  step-sum m n a = funExt λ f → cong (λ w → plus w (a f)) (differential-sum m n f)
    ∙ sym (W.associate (differential m f) (differential n f) (a f))
  step-zero : (a : Faces) → step (λ _ → zero-weight) a ≡ a
  step-zero a = funExt λ f → cong (λ z → plus z (a f))
    (cong (λ z → plus z zero-weight) (W.unitl zero-weight) ∙ W.unitl zero-weight)
    ∙ W.unitl (a f)
  impulses : (k : ℕ) → (Fin k → E) → (Fin k → Weight) → Edges
  impulses k ys ws e = fold k (λ i → impulse (ys i) (ws i) e)
  recover : (k : ℕ) (en : Fin k ≃ E) (m : Edges) → impulses k (fst en) (λ i → m (fst en i)) ≡ m
  recover k en m = funExt λ e → W.one k (λ i → impulse (fst en i) (m (fst en i)) e)
    (invEq en e) (away e)
    ∙ cong (λ v → impulse v (m v) e) (secEq en e)
    ∙ cong (λ b q → if b then m e q else zero-weight q) (CC.test-self decE e)
    where
    away : (e : E) (i : Fin k) → ¬ (i ≡ invEq en e) → impulse (fst en i) (m (fst en i)) e ≡ zero-weight
    away e i ne = cong (λ b q → if b then m (fst en i) q else zero-weight q)
      (CC.test-other decE (fst en i) e (λ p → ne (sym (retEq en i) ∙ cong (invEq en) p)))
  sums-total : CI.Closed side positive → (nf : ℕ) (fen : Fin nf ≃ F) (k : ℕ)
    (ys : Fin k → E) (ws : Fin k → Weight) (a : Faces)
    → PT.∥ (total nf fen (step (impulses k ys ws) a) ≡ total nf fen a) ∥₁
  sums-total closed nf fen zero ys ws a = PT.∣ cong (total nf fen) (step-zero a) ∣₁
  sums-total closed nf fen (suc k) ys ws a = PT.rec PT.squash₁
    (λ p → PT.map (λ q → cong (total nf fen) (step-sum (impulse (ys fzero) (ws fzero)) rest a) ∙ p ∙ q)
      (sums-total closed nf fen k (λ i → ys (fsuc i)) (λ i → ws (fsuc i)) a))
    (impulse-total closed nf fen (ys fzero) (ws fzero) (step rest a))
    where rest = impulses k (λ i → ys (fsuc i)) (λ i → ws (fsuc i))
  stokes : CI.Closed side positive → (nf : ℕ) (fen : Fin nf ≃ F)
    → isFinSet E → (m : Edges) (a : Faces)
    → PT.∥ (total nf fen (step m a) ≡ total nf fen a) ∥₁
  stokes closed nf fen (ne , finite) m a = PT.rec PT.squash₁
    (λ en → PT.map (λ p → cong (λ m → total nf fen (step m a)) (sym (recover ne (invEquiv en) m)) ∙ p)
      (sums-total closed nf fen ne (invEq en) (λ i → m (invEq en i)) a)) finite
