{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontInput where

-- The low part of the probe written in four free coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T

private module ProbeFrontArrival where
  -- At the end of the four selected paths the upper part is
  -- unchanged. The discrepancy is therefore the same point in
  -- the high loop space for every choice of comparison.
  open import Cubical.Data.Nat using (suc; _+_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open IsGroupHom
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import MarkedHighNull using (B)
  import MarkedSecondLayer as Layer
  import EMLoopEntry
  open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc; lCancel)
  import ProbeTopMismatch as T₀
  import ProbeMatchDecode as D
  open import ProbeFrontCore using (L; high; over; module At-point)
  open import ProbeFront using (module To-line)
  open import ProbeTopMismatch using (A; down; up)
  import MarkedHighNull
  import MarkedProbeRows

  module On (l : B →∙ Ω Layer.H) where
    open To-line l using (end)
    residual : typ L → typ B → typ A
    residual s y = At-point.rest s ∙ sym (fst down (fst l y))
    private
      abstract
        back : {C : Type} {x : C} (p q : x ≡ x) → p ≡ (p ∙ sym q) ∙ q
        back p q = rUnit p ∙ cong (p ∙_) (sym (lCancel q)) ∙ assoc _ _ _
    abstract
      arrive : (s : typ L) (y : typ B) →
        fst high (over s (end y)) ≡ fst up (residual s y) ∙ fst l y
      arrive s y r j (0 , tt) = (EMLoopEntry.Slot.lands 49 (D.slot3 l y) ∙ lUnit (D.slot3 l y)) r j
      arrive s y r j (1 , tt) = (EMLoopEntry.Slot.lands 50 (D.slot4 l y) ∙ lUnit (D.slot4 l y)) r j
      arrive s y r j (2 , tt) = (EMLoopEntry.Slot.lands 51 (D.slot5 l y) ∙ lUnit (D.slot5 l y)) r j
      arrive s y r j (3 , tt) = (EMLoopEntry.Slot.lands 57 (D.slot6 l y) ∙ lUnit (D.slot6 l y)) r j
      arrive s y r j (suc (suc (suc (suc i))) , t) = back
        (λ a → At-point.rest s a (i , t)) (λ a → fst l y a (4 + i , t)) r j

    module At-map {W : Pointed₀} (j : W →∙ L) (v : W →∙ B) where
      tail : W →∙ A
      fst tail w = residual (fst j w) (fst v w)
      snd tail = cong₂ _∙_ (cong At-point.rest (snd j))
        (cong (λ y → sym (fst down y)) (snd (l ∘∙ v))) ∙ sym (rUnit refl)
      abstract
        path : (w : typ W) → fst high (over (fst j w) (end (fst v w))) ≡
          fst (T₀.join (up ∘∙ tail) (l ∘∙ v)) w
        path w = arrive (fst j w) (fst v w)

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin)
open import MarkedHighNull using (B)
import MarkedSecondLayer as Layer
open import ProbeFront using (L; high; module To-line)
import ProbeTopMismatch as T₀
open import ProbeWideMark using (W; to-U)
open import ProbeWideTail using (line; rows)
open import PointwiseProbeNull using (module P)
open P using (U⁺)
open import TowerProbeComparison using (entry)
open import MarkedProbeRows using (module A)
module R = ProbeFrontArrival

s : U⁺ →∙ L
fst s u = fst (entry 3 ∘∙ P.project) u , fst (entry 4 ∘∙ P.project) u ,
  fst (entry 5 ∘∙ P.project) u , fst (entry 6 ∘∙ P.project) u ,
  fst (T₀.down ∘∙ (A.high ∘∙ P.project)) u
snd s i = snd (entry 3 ∘∙ P.project) i , snd (entry 4 ∘∙ P.project) i ,
  snd (entry 5 ∘∙ P.project) i , snd (entry 6 ∘∙ P.project) i ,
  snd (T₀.down ∘∙ (A.high ∘∙ P.project)) i

j = s ∘∙ to-U

private
  each : (u : typ U⁺) (i : Fin 8) →
    Path (pt Layer.H i ≡ pt Layer.H i) (λ t → fst high (fst s u) t i)
      (λ t → fst A.high (fst P.project u) t i)
  each u (0 , tt) = refl
  each u (1 , tt) = refl
  each u (2 , tt) = refl
  each u (3 , tt) = refl
  each u (suc (suc (suc (suc i))) , t) = refl
abstract
  agrees : high ∘∙ s ≡ A.high ∘∙ P.project
  agrees = →∙Homogeneous≡ {f∙ = high ∘∙ s} {g∙ = A.high ∘∙ P.project}
    (isHomogeneousPath _ _) (funExt λ u r t i → each u i r t)

module Frame (l : B →∙ Ω Layer.H) where
  module Z = R.On.At-map l j line using (tail; path)
  open Z public
  module S (w : typ W) = To-line.At-input l (fst j w) (fst line w) using (Accept; Target; module With; delta)
  open To-line.A l public using (Match)
  open S public using (Target; delta)
  abstract
    accept : (w : typ W) → S.Accept w
    accept w = rows w (0 , tt) , rows w (1 , tt) , rows w (2 , tt) , rows w (3 , tt)
  route : Match → (w : typ W) → fst j w ≡ Target w
  route p w = S.With.route w (accept w) p
