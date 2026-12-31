{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddSupport where

-- Split the odd factor after a finite dyadic tower. One summand
-- has exponent m. Only the q-primary subgroup remains unknown.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (Period)
open import PowerTorsion using (power-inverse)
import PowerTorsion

private module SplitPowerTorsion where
  -- For a subgroup containing G[m] and the q-primary subgroup,
  -- it suffices to check that m times its image is q-primary.
  -- The resulting chart is literally addition on representatives.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat using (ℕ; _·_; _^_; ·-comm)
  open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Subgroup using (imGroup; kerGroup≡)
  open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
  open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  import StemSeven.CoprimeSplit as CRT
  open IsGroupHom

  module At {G B : Group₀} (c : Comm G) (f : GroupHom B G)
    (m q : ℕ) (u : Inverse m q) where
    module M = Torsion G c m
    module Q = PowerTorsion.At {G} c q
    module A = GroupStr (snd G)
    L = imGroup f
    P = DirProd M.group Q.group

    private
      module S (k : ℕ) = CRT.On.Split G c m (q ^ k) (power-inverse {m} {q} u k)

      abstract
        separate : (x : fst M.group) (y : fst Q.group) → fst x A.· fst y ≡ A.1g → fst x ≡ A.1g
        separate (x , a) (y , b) h = T.rec (A.is-set _ _) (λ { (k , v) →
          let f = S.projector k
          in sym (A.·IdR x) ∙ cong₂ A._·_ (sym (S.fixed k x a)) (sym (S.killed k y v))
            ∙ sym (pres· (snd f) x y) ∙ cong (fst f) h ∙ pres1 (snd f) }) b

    module With (left : (x : fst G) → Period m G x → isInIm f x)
      (right : (x : fst G) → Q.Primary x → isInIm f x) where
      private
        module D = GroupStr (snd L)
        add : GroupHom P L
        fst add ((x , a) , (y , b)) = (x , left x a) D.· (y , right y b)
        snd add = makeIsGroupHom λ x y → Σ≡Prop (λ _ → T.squash₁)
          (AbGroupTheory.comm-4 (Group→AbGroup G c) _ _ _ _)

        abstract
          mono : isInjective add
          mono (x , y) h = ≡-× (kerGroup≡ M.scale e)
            (Σ≡Prop (λ _ → T.squash₁)
              (sym (A.·IdL (fst y)) ∙ cong (A._· fst y) (sym e) ∙ cong fst h))
            where
            e : fst x ≡ A.1g
            e = separate x y (cong fst h)

          reach : (x : fst L) → (k : ℕ) → Period (q ^ k) G (fst M.scale (fst x)) → isInIm add x
          reach (x , a) k v = T.∣ (l , r) , Σ≡Prop (λ _ → T.squash₁)
            (A.·Assoc _ _ _ ∙ cong (A._· x) (A.·InvR _) ∙ A.·IdL x) ∣₁
            where
            b : Period (m · (q ^ k)) G x
            b = cong (λ j → pos j ℤ[ G ]· x) (·-comm m (q ^ k)) ∙ multiply G x (q ^ k) m ∙ v
            z : fst G
            z = fst (S.projector k) x
            l : fst M.group
            l = z , S.lands k x b
            r : fst Q.group
            r = A.inv z A.· x , T.∣ k , S.complement k x b ∣₁

      Condition : Type
      Condition = (x : fst L) → Q.Primary (fst M.scale (fst x))

      chart : Condition → GroupEquiv P L
      chart h = BijectionIsoToGroupEquiv (bijIso add mono
        (λ x → T.rec T.squash₁ (λ { (k , v) → reach x k v }) (h x)))

      value : (h : Condition) (x : fst M.group) (y : fst Q.group) →
        fst (fst (fst (chart h)) (x , y)) ≡ fst x A.· fst y
      value _ _ _ = refl

open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; _^_)
open import Cubical.Data.Nat.Order using (¬-<-zero; pred-≤-pred)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInIm)
open import Cubical.Algebra.AbGroup.Base
open import StemSeven.TorsionTransfer using (module Torsion; Inverse)
open import GeneratedFrames using (Generated)
open import DyadicPowers using (module At; natural)
open import DyadicScale using (doubles)
open import PrimaryVanishing using (Free)
open import PrimeTransfer using (Reduced)
open import PrimeUnits using (Prime)

import OddComplement
import PrimeSupport
import DyadicSplitting

module For (V : AbGroup ℓ-zero) (r : ℕ) where
  module A = AbGroupStr (snd V)
  open DyadicSplitting.For V r using (G; Halves; L; Cancels; finite-cancel)
  open At V
  module M = Torsion G A.+Comm

  module Contained (p : ℕ) (u : Inverse p 2) where
    private module P = PowerTorsion.At {G} A.+Comm p
    private
      v = power-inverse {p} {2} u r
      s = M.scale (fst v)

      abstract
        section : (x : fst G) → Period p G x → D r (fst s x) ≡ x
        section x h = sym (natural s r x) ∙ cong (fst s) (doubles G r x) ∙ snd v G x h

      module C = P.Cover (mul r) s section

    abstract
      hit : (x : fst G) → P.Primary x → isInIm (mul r) x
      hit = C.hit

      simple : (x : fst G) → Period p G x → isInIm (mul r) x
      simple x a = T.∣ fst s x , section x a ∣₁

  module AtPrimes (m q : ℕ) (u : Inverse m 2) (v : Inverse q 2) (w : Inverse m q) where
    private
      module S = SplitPowerTorsion.At {G} {G} A.+Comm (mul r) m q w
      module X = S.With (Contained.simple m u) (Contained.hit q v)
      module P = PrimeSupport.At {G} A.+Comm q
    module Q = P.Q
    Outside : Type
    Outside = (i : ℕ) → Prime (3 + i) → ((3 + i) ≡ q) ⊎ (((3 + i) ≡ m) ⊎ Free (3 + i) G)

    module OnImage (cancel : Cancels)
        (exponent : T.∥ Σ[ t ∈ ℕ ] ((x : fst V) → Period (suc (2 · t)) G (D r x)) ∥₁)
        (small : Reduced m G) (outside : Outside) where
      private
        z : fst G → fst G
        z x = fst (M.scale m) (D r x)

        cases : (x : fst G) (p : ℕ) → Prime p → (p ≡ q) ⊎ P.Clear p (z x)
        cases x zero a = Empty.rec (¬-<-zero (fst a))
        cases x 1 a = Empty.rec (¬-<-zero (pred-≤-pred (fst a)))
        cases x 2 a = inr λ n p → cancel _ T.∣ fst (M.scale n) (fst (M.scale m) x) ,
          homPresℤ· (mul r) _ (pos n) ∙ cong (fst (M.scale n)) (homPresℤ· (mul r) x (pos m)) ∣₁
          (doubles G 1 _ ∙ p)
        cases x (suc (suc (suc i))) a with outside i a
        ... | inl e = inl e
        ... | inr (inl e) = inr (subst (λ j → P.Clear j (z x)) (sym e) (P.reduced m small (D r x)))
        ... | inr (inr h) = inr (P.free (3 + i) h (z x))

      abstract
        primary : (x : fst G) → Q.Primary (z x)
        primary x = T.rec T.squash₁ (λ { (k , h) →
          P.For.primary (z x) (cases x) (2 · k)
            (sym (homPresℤ· (M.scale m) _ (pos (suc (2 · k))))
              ∙ cong (fst (M.scale m)) (h x) ∙ rUnitℤ· G (pos m)) }) exponent

        condition : X.Condition
        condition (x , h) = T.rec T.squash₁ (λ { (y , e) →
          subst Q.Primary (cong (fst (M.scale m)) e) (primary y) }) h

      chart : GroupEquiv (DirProd (M.group m) Q.group) L
      chart = X.chart condition

    module Given (gen : Generated V) (divide : Halves) =
      OnImage (finite-cancel gen divide) (OddComplement.For.Bound.exponent V r gen divide)
