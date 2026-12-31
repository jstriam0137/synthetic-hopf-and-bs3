{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenFifthInclusion where

-- The two-primary kernel of H₅ is the double suspension of the
-- unique involution in π₁₈(S³). The vanishing π₂₁(S⁹)=0 gives an
-- integral monomorphism from the James fibre in this degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat.Base using (ℕ; _^_)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.FourthStem using (q)
open import ThreeByThree using (send; Period)
open import FiveFibre using (James; Agreement)
open import UnstableClient using (quaternionic)
open import FibreCohomology using (down)
open import FifteenCirclePrimes using (G)
import Cubical.Data.Empty
import Cubical.Algebra.Group.Subgroup
import FifteenThirdBinary as B
import FifteenThirdExponent as X
import TwelfthIntegral as Twelve
import MultipleLift
import PrimeTransfer
import BinaryTorsionSequence
import FifthJamesHalves
import FiveJames
import LoopHopf
import NineJamesDetection as Detection
import LoopCancellation
open IsGroupHom

A₄ = π'Gr 18 (S₊∙ 4)
A₅ = π'Gr 19 (S₊∙ 5)
A₉ = π'Gr 19 (S₊∙ 9)
E₃ = suspMapπ'Hom {A = S₊∙ 3} 17
E₄ = suspMapπ'Hom {A = S₊∙ 4} 18
E² = compGroupHom E₃ E₄
module L = LoopHopf.Between (S₊∙ 4) (S₊∙ 8)
H : James → GroupHom A₅ A₉
H h = L.H h 18
x = fst (fst (fst B.chart) fone)
a = fst E² x

private
  e = fst (quaternionic 17)
  post = π'∘∙Hom 18 q
  module A = GroupStr (snd A₄)
  abstract
    right : (z : fst G) → fst e (1π' 19 , z) ≡ fst E₃ z
    right z = cong (A._· fst E₃ z) (pres1 (snd post)) ∙ A.·IdL _

    mono : isMono E₃
    mono {u} {v} q = cong snd (sym (retEq e (1π' 19 , u)) ∙ cong (invEq e)
      (right u ∙ q ∙ sym (right v)) ∙ retEq e (1π' 19 , v))

    onto : (v : fst A₄) → Σ[ z ∈ fst G ] fst E₃ z ≡ v
    onto v = z , sym (right z) ∙ cong (λ u → fst e (u , z))
      (isContr→isProp Twelve.seven _ _) ∙ secEq e v
      where
      z : fst G
      z = snd (invEq e v)

    live : ¬ (x ≡ 1π' 18)
    live p = snotz (cong fst (sym (retEq (fst B.chart) fone)
      ∙ cong (invEq (fst B.chart)) (Cubical.Algebra.Group.Subgroup.kerGroup≡
        B.Primary.scale p ∙ sym (pres1 (snd B.chart))) ∙ retEq (fst B.chart) fzero))

    choice : (z : fst G) → Period 2 G z → (z ≡ 1π' 18) ⊎ (z ≡ x)
    choice z t = by (invEq (fst B.chart) (z , t)) (cong fst (secEq (fst B.chart) (z , t)))
      where
      by : (i : _) → fst (fst (fst B.chart) i) ≡ z → (z ≡ 1π' 18) ⊎ (z ≡ x)
      by (0 , _) p = Sum.inl (sym p ∙ cong fst (pres1 (snd B.chart)))
      by (1 , _) p = Sum.inr (sym p)
      by (2 , ()) p

    cover : (v : fst A₄) → Period 2 A₄ v → (fst E₄ v ≡ 1π' 20) ⊎ (fst E₄ v ≡ a)
    cover v t = let (z , e) = onto v in Sum.rec
      (λ p → Sum.inl (cong (fst E₄) (sym e ∙ cong (fst E₃) p ∙ pres1 (snd E₃))
        ∙ pres1 (snd E₄))) (λ p → Sum.inr (cong (fst E₄) (sym e ∙ cong (fst E₃) p)))
      (choice z (mono {pos 2 ℤ[ G ]· z} {1π' 18}
        (homPresℤ· E₃ z (pos 2) ∙ cong (pos 2 ℤ[ A₄ ]·_) e ∙ t ∙ sym (pres1 (snd E₃)))))

abstract
  thirty : (v : fst A₄) → Period 30 A₄ v
  thirty v = let (z , p) = onto v in
    cong (pos 30 ℤ[ A₄ ]·_) (sym p) ∙ send {n = 30} E₃ z (X.exponent z)

  period : Period 2 A₅ a
  period = send {n = 2} E² x (snd (fst (fst B.chart) fone))

module On (h : James) (p : Agreement h) where
  module J = FifthJamesHalves.On h p
  module F = J.F
  module D = J.G
  module U = L.With h J.I₀.j (λ _ → refl) 18
  module V = L.Target 18
  module M = L.Source 18
  W = π'Gr 18 F.fib
  i = D.A→B 18
  project = compGroupHom (F.fib→A 18) M.up
  private
    c = isConnectedSubtr 4 3 J.I₀.connected
    module N = Detection.For D.fib c using (halves)
    module C = LoopCancellation.For D.fib c 16
      (λ u t → down u 19 (down u 20 (J.high u t))) using (cancel)
    c₄ = π'-comm 17 {A = S₊∙ 4}
    cw = π'-comm 17 {A = F.fib}
    module Square = MultipleLift.By.Exact 2 (D.fib→A 18) i (D.B→fib 17)
      (D.Ker-A→B⊂Im-fib→A 18) (D.Im-fib→A⊂Ker-A→B 18)
      (D.Ker-B→fib⊂Im-A→B 17) (D.Im-A→B⊂Ker-B→fib 17)
      c₄ (N.halves 16 (λ u t → down u 19 (down u 20 (J.high u t)))) C.cancel using (square)
    module O = BinaryTorsionSequence.Odd 15 (inverse 2 15 1 7 refl) c₄ thirty using (reduced)
    module P = PrimeTransfer.Along 2 c₄ cw i Square.square O.reduced using (onto; reduce; reflect)

    abstract
      inject : isInjective project
      inject v r = T.rec (S.squash₂ _ _) (λ { (z , t) → sym t
        ∙ cong (fst (F.B→fib 18)) (isoFunInjective (fst (L.Target.adj 19)) z _
          (isContr→isProp Twelve.nine _ _)) ∙ pres1 (snd (F.B→fib 18)) })
        (F.Ker-fib→A⊂Im-B→fib 18 v (isoFunInjective (fst M.adj) _ _ (r ∙ sym (pres1 (snd M.up)))))

  abstract
    liftable : (t : fst A₅) → isInKer (H h) t → isInIm project t
    liftable t r = T.map (λ { (v , t′) → v , cong (fst M.up) t′ ∙ Iso.sec (fst M.adj) t })
      (F.Ker-A→B⊂Im-fib→A 18 (fst M.down t)
        (isoFunInjective (fst V.adj) _ _ (r ∙ sym (pres1 (snd V.up)))))

    killed : isInKer (H h) a
    killed = U.annihilate (fst E₃ x)

    injects : (v : fst A₄) → Period 2 A₄ v → isInKer E₄ v → v ≡ 1π' 19
    injects v t r = P.reflect v t (inject _ (sym (U.square v) ∙ r))

    nonzero : ¬ (a ≡ 1π' 20)
    nonzero r = live (mono {x} {1π' 18}
      (injects (fst E₃ x) (send {n = 2} E₃ x (snd (fst (fst B.chart) fone))) r ∙ sym (pres1 (snd E₃))))

    cases : (k : ℕ) (u : fst A₅) → Period (2 ^ k) A₅ u → isInKer (H h) u →
      T.∥ (u ≡ 1π' 20) ⊎ (u ≡ a) ∥₁
    cases k u t r = T.rec T.squash₁ (λ { (v , s) → by v s }) (liftable u r)
      where
      by : (v : fst W) → fst project v ≡ u → T.∥ (u ≡ 1π' 20) ⊎ (u ≡ a) ∥₁
      by v s = T.map (λ { (z , l) → subst (λ y → (y ≡ 1π' 20) ⊎ (y ≡ a))
          (U.square (fst z) ∙ cong (fst project) (cong fst l) ∙ s) (cover (fst z) (snd z)) })
        (P.onto (v , P.reduce k v (inject _
          (homPresℤ· project v (pos (2 ^ k)) ∙ cong (pos (2 ^ k) ℤ[ A₅ ]·_) s ∙ t))))

abstract
  nonzero : ¬ (a ≡ 1π' 20)
  nonzero r = T.rec Cubical.Data.Empty.isProp⊥ (λ { (h , p) → On.nonzero h p r }) FiveJames.extension
