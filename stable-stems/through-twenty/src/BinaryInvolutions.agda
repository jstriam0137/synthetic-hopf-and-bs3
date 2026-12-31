{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryInvolutions where

-- Cardinal information that remembers the level of torsion.
-- The rows at level one count the independent involutions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _^_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Fin.Properties using (pigeonhole; discreteFin)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (Discrete; EquivPresDiscrete; ¬_; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C)
open import PeriodCharts using (period)
open import BinaryDescent using (doubles; from-primary)
open import BinaryBounds using (Upper)
open import BinarySaturation using (Size; Part)
open import FiniteKernelLift using (Family)
open import KernelLabels using (Reach; restricted)
import CyclicPrimaryLine
import KernelLabels
open IsGroupHom

Large : Group₀ → Type₀
Large G = T.∥ Σ[ x ∈ Part G ] ¬ Period 4 G (fst x) ∥₁

module Along {G : Group₀} (c : Comm G) where
  module A (r : ℕ) = Torsion G c (2 ^ r)
  Involutions : ℕ → Type₀
  Involutions n = T.∥ Family n (fst (A.group 1)) ∥₁
  Exponent : Type₀
  Exponent = (x : Part G) → Period 8 G (fst x)

  module AtSize (n : ℕ) (e : Fin n ≃ Part G) where
    private
      d : Discrete (Part G)
      d = EquivPresDiscrete e discreteFin
    abstract
      upper : Upper {G} n c
      upper = from-primary G c n (equivalence-bound e (fin-bound n))

      dec : (r : ℕ) → Discrete (fst (A.group r))
      dec r x y with d (fst x , T.∣ r , doubles G r _ ∙ snd x ∣₁)
        (fst y , T.∣ r , doubles G r _ ∙ snd y ∣₁)
      ... | yes p = yes (kerGroup≡ (A.scale r) (cong fst p))
      ... | no b = no (λ p → b (Σ≡Prop (λ _ → T.squash₁) (cong fst p)))

  abstract
    upper : (n : ℕ) → Size n G → Upper {G} n c
    upper n w r = T.rec (StemThree.FiniteFamilyBound.isPropBound _ _)
      (λ e → AtSize.upper n e r) w

module Line {G : Group₀} (x : fst G) (order : Period 8 G x) (live : ¬ Period 4 G x) where
  module A = Generated G x 7 order
  open A public using (hom)
  private
    module L = CyclicPrimaryLine.With {G = C 8} 0 3 7 idGroupEquiv refl

    abstract
      test : (i : Fin 8) → isInKer hom i → Period 2 (C 8) i → i ≡ fzero
      test i z t with L.cover i t
      ... | (zero , tt) , e = sym e
      ... | (suc zero , tt) , e = Empty.rec (live (cong (fst hom) e ∙ z))

      reduce : (k : ℕ) (i : Fin 8) → isInKer hom i → Period (2 ^ k) (C 8) i → i ≡ fzero
      reduce zero i z t = sym (GroupStr.·IdR (snd (C 8)) i) ∙ t
      reduce (suc k) i z t = reduce k i z (test _ (homPresℤ· hom i (pos (2 ^ k))
        ∙ cong (pos (2 ^ k) ℤ[ G ]·_) z ∙ rUnitℤ· G _) (sym (multiply (C 8) i 2 (2 ^ k)) ∙ t))

  abstract
    injective : isInjective hom
    injective i z = reduce 3 i z (period 7 1 i)

  family : Family 8 (fst G)
  family = fst hom , isInjective→isMono hom injective

-- An element of order sixteen gives eight distinct double values.
-- They force the kernel of doubling to have at most m elements.
open import Cubical.Data.Nat.Order using (_<_)
module Height {G : Group₀} (c : Comm G) (m n : ℕ) (less : m < n)
  (e : Fin (8 · m) ≃ Part G) (bits : Family n (fst (Torsion.group G c 2))) where
  module A = Along {G} c
  module S = A.AtSize (8 · m) e
  private
    module B = GroupStr (snd G)
    dbl = Torsion.scale G c 2

    module Long (x : fst G) (t : Period 16 G x) (live : ¬ Period 8 G x) where
      y = fst dbl x
      module L = Line {G} y (sym (multiply G x 8 2) ∙ t)
        (λ q → live (multiply G x 4 2 ∙ q))
      abstract
        reach : (i : Fin 8) → Reach dbl (fst L.hom i)
        reach i = T.∣ pos (fst i) ℤ[ G ]· x , homPresℤ· dbl x (pos (fst i)) , 4 ,
          send {n = 16} (Torsion.scale G c (fst i)) x t ∣₁

        small : Bound m (Ker (restricted c dbl 1))
        small = KernelLabels.binary c dbl 7 m S.upper L.family reach 1

        impossible : Empty.⊥
        impossible = T.rec Empty.isProp⊥ (λ { (v , p) →
          let i , j , ne , u = pigeonhole {m = m} {n = n} less v in
          ne (snd bits (cong fst (p i j u))) })
          (small n (λ i → fst bits i , snd (fst bits i)))

    abstract
      step : (x : fst G) → Period 16 G x → Period 8 G x
      step x t with S.dec 4
        (pos 8 ℤ[ G ]· x , send {n = 16} (Torsion.scale G c 8) x t) (B.1g , rUnitℤ· G (pos 16))
      ... | yes p = cong fst p
      ... | no f = Empty.rec (Long.impossible x t (λ p → f (kerGroup≡ (A.A.scale 4) p)))

      reduce : (r : ℕ) (x : fst G) → Period (2 ^ r) G x → Period 8 G x
      reduce zero x t = cong (pos 8 ℤ[ G ]·_) (sym (B.·IdR x) ∙ t) ∙ rUnitℤ· G _
      reduce (suc r) x t = step x (multiply G x 8 2
        ∙ reduce r (fst dbl x) (sym (homPresℤ· dbl x (pos (2 ^ r))) ∙ sym (multiply G x 2 (2 ^ r)) ∙ t))

  abstract
    exponent : A.Exponent
    exponent (x , a) = T.rec (B.is-set _ _) (λ { (r , t) → reduce r x (sym (doubles G r x) ∙ t) }) a

abstract
  height : {G : Group₀} (c : Comm G) (m n : ℕ) → m < n →
    Size (8 · m) G → Along.Involutions {G} c n → Along.Exponent {G} c
  height {G} c m n less s a x = T.rec2 (GroupStr.is-set (snd G) _ _)
    (λ e b → Height.exponent {G} c m n less e b x) s a

  family : {G : Group₀} (c : Comm G) (n : ℕ) → Size n G → Along.Exponent {G} c →
    T.∥ Family n (fst (Torsion.group G c 8)) ∥₁
  family {G} c n s t = T.map (λ e → (λ i → fst (fst e i) , t (fst e i)) ,
    λ {i} {j} p → sym (retEq e i) ∙ cong (invEq e)
      (Σ≡Prop (λ _ → T.squash₁) (cong fst p)) ∙ retEq e j) s
