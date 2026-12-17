{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleConeTest where

-- The suspended collapse of the degree-three pair lifts into the
-- degree-three fibre. A null composite with its adjoint therefore
-- forces the fifth suspension of the top coordinate to be null.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lCancel; rCancel; assoc; lUnit)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (1π')
open import StemSeven.CellCollapse using (collapse)
open import TripleSphereFibre using (three; Y; module F)
open import TripleSphereAction using () renaming (degree to triple-degree)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspendedClasses using (S; up∙; compose)
open import BoundaryTest using (module Adj)
open import CellObstruction using (Null; pointed)

d = degree 4 3
C = P.cofib∙ (fst d)
q : C →∙ S₊∙ 6
q = collapse , refl

private
  iterate : (k : ℕ) → S₊∙ (suc (k + 4)) →∙ S₊∙ (suc (k + 4))
  iterate zero = d
  iterate (suc k) = suspFun∙ (fst (iterate k))

  abstract
    raised : (k : ℕ) → ∣ iterate k ∣₂ ≡ ∣ degree (k + 4) 3 ∣₂
    raised zero = refl
    raised (suc k) = cong (ST.map λ x → suspFun∙ (fst x)) (raised k)
      ∙ ordinary-degree-class (k + 4) 3

    same : T.∥ three ≡ up∙ 6 d ∥₁
    same = Iso.fun ST.PathIdTrunc₀Iso
      (triple-degree 10 ∙ pinchMultiple-class 10 3 (idfun∙ _) ∙ sym (raised 6))

  next : fst (up∙ 1 d) ∘ fst q ≡ (λ _ → north)
  next i (P.inl _) = north
  next i (P.inr x) = merid x (~ i)
  next i (P.push x j) = merid (fst d x) (j ∧ ~ i)

  abstract
    zero-up : {A B : Pointed₀} (k : ℕ) (g : A →∙ B) →
      fst g ≡ (λ _ → pt B) → fst (up∙ k g) ≡ (λ _ → pt (S k B))
    zero-up zero g p = p
    zero-up {A} {B} (suc k) g p = cong suspFun (zero-up k g p)
      ∙ funExt λ { north → refl ; south → λ i → merid (pt (S k B)) (~ i)
        ; (merid x j) → λ i → merid (pt (S k B)) (j ∧ ~ i) }

Detects : (typ C → typ Y) → Type₀
Detects w = (g : S₊∙ 13 →∙ C) → Null (w ∘ fst g) → ∣ up∙ 5 (q ∘∙ g) ∣₂ ≡ 1π' 18

Result = T.∥ Σ[ w ∈ (typ C → typ Y) ] Detects w ∥₁

module With (e : three ≡ up∙ 6 d) where
  private
    abstract
      vanishes : fst three ∘ fst (up∙ 5 q) ≡ (λ _ → north)
      vanishes = cong (λ z → fst z ∘ fst (up∙ 5 q)) e
        ∙ cong fst (sym (compose 5 (up∙ 1 d) q)) ∙ zero-up 5 (up∙ 1 d ∘∙ q) next

  module At (base : funExt⁻ vanishes north ≡ snd three) where
    lift : S 5 C →∙ F.fib
    fst lift x = fst (up∙ 5 q) x , funExt⁻ vanishes x
    snd lift i = north , base i

    module A₄ = Adj {S 4 C} lift
    module A₃ = Adj {S 3 C} A₄.lower
    module A₂ = Adj {S 2 C} A₃.lower
    module A₁ = Adj {S 1 C} A₂.lower
    module A₀ = Adj {C} A₁.lower

    w = A₀.lower

    abstract
      detects : (g : S₊∙ 13 →∙ C) → Null (fst w ∘ fst g) → ∣ up∙ 5 (q ∘∙ g) ∣₂ ≡ 1π' 18
      detects g h = pointed (up∙ 5 (q ∘∙ g))
        (T.map (λ { (x , p) → fst x , cong fst (compose 5 q g) ∙ cong (fst ∘_) p })
          (A₄.raise (fst (up∙ 4 g)) (A₃.raise (fst (up∙ 3 g))
            (A₂.raise (fst (up∙ 2 g)) (A₁.raise (fst (up∙ 1 g)) (A₀.raise (fst g) h))))))

  abstract
    result : Result
    result = Tr.rec T.squash₁ (λ p → T.∣ fst (At.w p) , At.detects p ∣₁)
      (fst (isConnectedPath 1 (isConnectedPath 2
        (isConnectedSubtr 3 9 (sphereConnected 11)) (fst three north) north)
          (funExt⁻ vanishes north) (snd three)))

abstract
  exists : Result
  exists = T.rec T.squash₁ With.result same
