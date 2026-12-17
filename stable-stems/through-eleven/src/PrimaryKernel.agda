{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryKernel where

-- Separation in π₁₅(S⁷) before suspending. The extra boundary cannot
-- cancel a primary term against a suspension from π₁₄(S³).
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FiveFibre using (James; Agreement)
open import FourthIntersection using (Div)
open import EtaTop using (B; top; E₃)
open import PrimaryProjection using (Source; term; lower; on-susp; section; square)
open import PrimaryBoundary using (A; E; Composite)
import PrimaryBoundary
import SevenAlgebra
import SevenDescent as D
import EightDescent as L
open IsGroupHom

private
  module A = GroupStr (snd A)
  module B = GroupStr (snd B)
  module M = GroupStr (snd Source)

module On (h : James) (p : Agreement h) where
  module P = PrimaryBoundary.On h p
  module V = P.V
  open V using (module F; module G; include)
  K = π'Gr 14 F.fib
  module K = GroupStr (snd K)
  extra = fst L.E₈ L.ση₈
  Exceptional = T.∥ Σ[ b ∈ fst A ] (¬ isInKer top b) × (fst include b ≡ fst P.d extra) ∥₁
  Origin : fst A → Type₀
  Origin x = T.∥ Σ[ a ∈ fst A ] Composite a × (fst include a ≡ fst include x) ∥₁

  private
    abstract
      divisible : (n : ℕ) (x : fst V.B) → Div V.B (2 ^ n) x
      divisible zero x = T.∣ x , GroupStr.·IdR (snd V.B) x ∣₁
      divisible (suc n) x = T.rec T.squash₁ (λ { (v , q) → T.map
        (λ { (y , r) → y , multiply V.B y 2 (2 ^ n) ∙ cong (pos 2 ℤ[ V.B ]·_) r ∙ q })
        (divisible n v) }) (V.halves x)

      deep : (n : ℕ) (x : fst A) → isInKer include x → Div A (2 ^ n) x
      deep n x q = T.rec T.squash₁ (λ { (v , r) → T.map
        (λ { (y , t) → fst (G.fib→A 14) y ,
          sym (homPresℤ· (G.fib→A 14) y (pos (2 ^ n))) ∙ cong (fst (G.fib→A 14)) t ∙ r })
        (divisible n v) }) (G.Ker-A→B⊂Im-fib→A 14 x q)

      same : (x y : fst A) → fst include x ≡ fst include y → isInKer include (x A.· A.inv y)
      same x y q = pres· (snd include) x (A.inv y)
        ∙ cong₂ K._·_ q (presinv (snd include) y) ∙ K.·InvR _

      agree : (x y : fst A) → fst include x ≡ fst include y → fst top x ≡ fst top y
      agree x y q = GroupTheory.·CancelR B (B.inv (fst top y))
        (cong (fst top x B.·_) (sym (presinv (snd top) y))
          ∙ sym (pres· (snd top) x (A.inv y))
          ∙ T.rec (B.is-set _ _) (λ { (v , t) → cong (fst top) (sym t)
            ∙ homPresℤ· top v (pos 2) ∙ SevenAlgebra.source _ }) (deep 1 _ (same x y q))
          ∙ sym (B.·InvR _))

      vanishes : (a : fst A) → Composite a → isInKer top a
      vanishes a (v , k , t) = cong (fst top) (sym t) ∙ homPresℤ· top (term v) k
        ∙ cong (k ℤ[ B ]·_) (square v) ∙ rUnitℤ· B k

      reduce : Exceptional → (x : fst A) → isInKer top x → (z : fst L.A₉) →
        fst P.d z ≡ fst include x → Origin x
      reduce exc x zero-x z eq = T.rec T.squash₁ (λ { (t , q) → T.rec T.squash₁
        (λ { (v , r) → cases t q (subst P.Good r (P.primary v)) }) (D.descent t) }) (L.descend z)
        where
        cases : (t : fst L.A₇) →
          ((z ≡ fst D.upper t) ⊎ (z ≡ fst L.E₈ (GroupStr._·_ (snd L.A₈) (fst L.E₇ t) L.ση₈)))
          → P.Good (fst D.upper t) → Origin x
        cases t (inl r) = T.map (λ { (a , u , w) → a , u , w ∙ cong (fst P.d) (sym r) ∙ eq })
        cases t (inr r) = T.rec2 T.squash₁ (λ { (b , nz , eb) (a , u , ea) →
          let compare = pres· (snd include) a b ∙ cong₂ K._·_ ea eb
                ∙ sym (pres· (snd P.d) (fst D.upper t) extra)
                ∙ cong (fst P.d) (sym (r ∙ pres· (snd L.E₈) _ _)) ∙ eq
          in Empty.rec (nz (sym (B.·IdL _) ∙ cong (B._· fst top b) (sym (vanishes a u))
            ∙ sym (pres· (snd top) a b) ∙ agree _ _ compare ∙ zero-x)) }) exc

  abstract
    primary : Exceptional → (x : fst Source) → isInKer E (fst E₃ x) → Origin (fst E₃ x)
    primary exc x q = T.rec T.squash₁ (λ { (z , r) → reduce exc _ (on-susp x) z r })
      (P.boundary _ q)

    residual : (x : fst Source) (a : fst A) → fst include a ≡ fst include (fst E₃ x) →
      (n : ℕ) → Div Source (2 ^ n) (x M.· M.inv (fst lower a))
    residual x a q n = T.map (λ { (v , t) → fst lower v ,
      sym (homPresℤ· lower v (pos (2 ^ n))) ∙ cong (fst lower) t
        ∙ pres· (snd lower) (fst E₃ x) (A.inv a) ∙ cong₂ M._·_ (section x) (presinv (snd lower) a) })
      (deep n _ (same _ _ (sym q)))
