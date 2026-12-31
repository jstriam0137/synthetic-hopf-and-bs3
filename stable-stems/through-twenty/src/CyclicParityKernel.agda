{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicParityKernel where

-- Any character of exponent two on a cyclic group factors
-- through each surjective binary coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Empty as Empty using ()
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period)
open IsGroupHom

C₂ = ℤGroup/ 2

module At {A B : Group₀} (n : ℕ) (e : GroupEquiv (ℤGroup/ suc n) A)
  (χ : GroupHom A C₂) (onto : isSurjective χ)
  (f : GroupHom A B) (order : (x : fst A) → Period 2 B (fst f x)) where
  private
    module K = Chart n A e
    module U = GroupStr (snd C₂)
    module V = GroupStr (snd B)
    u = K.generator
    v = fst f u
    abstract
      hit : fst χ u ≡ fone
      hit = ℤ/2-elim {A = λ b → fst χ u ≡ b → fst χ u ≡ fone} impossible (λ p → p) (fst χ u) refl
        where
        impossible : isInKer χ u → fst χ u ≡ fone
        impossible t = T.rec (U.is-set _ _) (λ { (x , q) → Empty.rec (snotz (cong fst
          (sym q ∙ cong (fst χ) (sym (K.generates x))
          ∙ homPresℤ· χ u (pos (fst (invEq (fst e) x)))
          ∙ cong (pos (fst (invEq (fst e) x)) ℤ[ C₂ ]·_) t
          ∙ rUnitℤ· C₂ (pos (fst (invEq (fst e) x)))))) }) (onto fone)

    step : (k : ℕ) → pos k ℤ[ C₂ ]· fone ≡ U.1g → Period k B v
    step zero _ = refl
    step (suc zero) p = Empty.rec (snotz (cong fst p))
    step (suc (suc k)) p = V.·Assoc v v _ ∙ cong₂ V._·_ v²
      (step k (sym (U.·IdL _) ∙ sym (U.·Assoc fone fone _) ∙ p)) ∙ V.·IdL _
      where
      v² : v V.· v ≡ V.1g
      v² = cong (v V.·_) (sym (V.·IdR v)) ∙ order u

  abstract
    kill : (x : fst A) → isInKer χ x → isInKer f x
    kill x p = cong (fst f) (sym (K.generates x)) ∙ homPresℤ· f u (pos k)
      ∙ step k (cong (pos k ℤ[ C₂ ]·_) (sym hit) ∙ sym (homPresℤ· χ u (pos k))
        ∙ cong (fst χ) (K.generates x) ∙ p)
      where
      k : ℕ
      k = fst (invEq (fst e) x)
