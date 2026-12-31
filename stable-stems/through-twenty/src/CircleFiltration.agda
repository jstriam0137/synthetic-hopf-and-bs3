{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CircleFiltration where

-- The even skeleta of the circle bundle R have one pair in
-- dimensions 2j−1 and 2j for each j ≥ 2. Carry only the previous
-- skeleton and its last attaching map, so the induction is uniform.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; sphere)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.CellChain using (chain)
open import StemSeven.EnhancedChain using (enhanced)
open import StemSeven.TwoCells using (Two)
open import StemSeven.WordBundle using (Rstage; bottom)
open import StemSeven.MooreJamesCell using (R)
import StemSeven.MiddleOrder as Order
import StemSeven.InitialDegree as Initial
import NineIncidence
open NineIncidence.Stages using (step; read; attach; connected)
open import MooreUnitLayers using (DegreeOf)
open import CircleDividedPowers using (chart)

dim : ℕ → ℕ
dim r = 4 + r · 2

module On {ℓ : Level} (Property : ℕ → Type₀ → Type ℓ)
  (first : (u : S₊ 3 → S₊ 3) → DegreeOf 2 u 2 → Property 0 (P.cofib u))
  (advance : (r : ℕ) {X : Type₀} (u : S₊ (dim r) → X) (v : S₊ (suc (dim r)) → P.cofib u) →
    DegreeOf (dim r) (collapse ∘ v) (3 + r) → Property r X → Property (suc r) (P.cofib v)) where

  Stage : ℕ → Type (ℓ-max (ℓ-suc ℓ-zero) ℓ)
  Stage r = Σ[ X ∈ Type₀ ] Σ[ u ∈ (S₊ (dim r) → X) ]
    Dimension ℓ-zero (dim r) X × Property r X × (P.cofib u ≃ Rstage (2 + r))

  private
    -- The initial degree calculation uses the first five word stages.
    initial : T.∥ Stage zero ∥₁
    initial =
      T.rec T.squash₁ (λ { (a₃ , a₄ , e₂ , r₄ , p₄) →
      T.rec T.squash₁ (λ { (a₅ , a₆ , e₃ , r₆ , p₆) →
      T.rec T.squash₁ (λ { (a₇ , a₈ , e₄ , r₈ , p₈) →
      T.map (λ { (a₉ , a₁₀ , e₅ , r , p) →
        let s = enhanced (chain a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ r p
                  (read 5 e₅) (connected 5 e₅)) r₄ p₄ r₆ p₆ r₈ p₈
        in P.cofib a₃ , a₄ , attach 3 a₃ (sphere 3) , first a₃ (Initial.On.pointed s) , e₂
        }) (step 4 e₄) }) (step 3 e₃) }) (step 2 e₂) }) (step 1 bottom)

    raise : (r : ℕ) → Stage r → T.∥ Stage (suc r) ∥₁
    raise r (X , u , d , h , e) = T.map add
      (subst (λ j → T.∥ Two j (P.cofib u) (Rstage (3 + r)) ∥₁) index (step (2 + r) e))
      where
      index : (2 + r) + (2 + r) ≡ dim r
      index = solveℕ!
      add : Two (dim r) (P.cofib u) (Rstage (3 + r)) → Stage (suc r)
      add (a , b , k , t , p) = P.cofib a , b , attach (suc (dim r)) a d' ,
        advance r u a M.pointed h , k
        where
        d' = attach (dim r) u d
        module M = Order.On (3 + r · 2) u d a d' b t p
          (read (3 + r) k) (connected (3 + r) k) (suc r)
          (fst (chart (suc r))) (snd (chart (suc r)))

  abstract
    stages : (r : ℕ) → T.∥ Stage r ∥₁
    stages zero = initial
    stages (suc r) = T.rec T.squash₁ (raise r) (stages r)

    cover : (r : ℕ) → T.∥ Σ[ X ∈ Type₀ ] Σ[ i ∈ (X → R) ]
      isConnectedFun (suc (dim r)) i × Property r X ∥₁
    cover r = T.map project (stages r)
      where
      project : Stage r → Σ[ X ∈ Type₀ ] Σ[ i ∈ (X → R) ]
        isConnectedFun (suc (dim r)) i × Property r X
      project (X , u , d , h , e) = X , i ∘ P.inr ,
        isConnectedComp i P.inr (suc (dim r))
          (isConnectedFunSubtr (suc (dim r)) 1 i (connected (2 + r) e))
          (inrConnected (suc (dim r)) (λ _ → tt) u
            (isConnected→isConnectedFun (suc (dim r)) (sphereConnected (dim r)))) , h
        where
        i : P.cofib u → R
        i = read (2 + r) e
