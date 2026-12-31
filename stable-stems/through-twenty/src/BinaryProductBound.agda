{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryProductBound where

-- A marked finite family in one direct factor gives an upper
-- bound on the other. The full integral group need not be finite.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_; ·-comm)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (send; Period)
open import FiniteKernelLift using (Family)
open import KernelLabels using (Reach; restricted)
open import BinaryBounds using (Upper)
import KernelLabels
import PeriodCharts as Tm
open import RelativeMultiple using (Killed)
open import Cubical.Relation.Nullary using (Discrete; yes; no; Dec)
open import Cubical.Data.Nat using (·-identityˡ)
open import BinaryAscent using (Lower; through)
import BinaryKernelBound
open IsGroupHom

module At {G A B : Group₀} (c : Comm G) (d : Comm B) (e : GroupEquiv (DirProd A B) G) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    left : GroupHom A G
    left = compGroupHom ((λ x → x , Y.1g) , makeIsGroupHom (λ _ _ →
      Cubical.Data.Sigma.≡-× refl (sym (Y.·IdR _)))) (GroupEquiv→GroupHom e)
    right : GroupHom B G
    right = compGroupHom ((λ y → X.1g , y) , makeIsGroupHom (λ _ _ →
      Cubical.Data.Sigma.≡-× (sym (X.·IdR _)) refl)) (GroupEquiv→GroupHom e)
    read : GroupHom G A
    read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) (fst , makeIsGroupHom (λ _ _ → refl))

  abstract
    bound : (m n k : ℕ) → Upper {G} (suc m · n) c →
      (a : Family (suc m) (fst A)) → ((i : Fin (suc m)) → Period (2 ^ k) A (fst a i)) →
      Upper {B} n d
    bound m n k small a order r l x = T.map (λ { (v , t) → v , λ i j p →
      kerGroup≡ (Torsion.scale B d (2 ^ r)) (cong snd
        (sym (retEq (fst e) (X.1g , fst (x i))) ∙ cong (invEq (fst e))
          (cong (λ w → fst (fst w)) (t i j p)) ∙ retEq (fst e) (X.1g , fst (x j)))) })
      (KernelLabels.binary c read m n small a lifts r l (λ j →
        (fst right (fst (x j)) , send {n = 2 ^ r} right _ (snd (x j))) ,
        cong fst (retEq (fst e) (X.1g , fst (x j)))))
      where
      lifts : (i : Fin (suc m)) → Reach read (fst a i)
      lifts i = T.∣ fst left (fst a i) , cong fst (retEq (fst e) (fst a i , Y.1g)) ,
        k , send {n = 2 ^ k} left _ (order i) ∣₁

    finite : (m n : ℕ) → Killed (suc m) A → Killed (suc n) B →
      Killed (suc m · suc n) G
    finite m n u v = Tm.along (suc m · suc n) e (Tm.both {A} {B} (suc m · suc n)
      (subst (λ j → Killed j A) (·-comm (suc n) (suc m)) (Tm.times {A} (suc n) (suc m) u))
      (Tm.times {B} (suc m) (suc n) v))

  private
    module V = BinaryKernelBound.At d right
    abstract
      mono : isMono right
      mono {x} {y} p = cong snd (sym (retEq (fst e) (X.1g , x)) ∙ cong (invEq (fst e)) p
        ∙ retEq (fst e) (X.1g , y))

      compare : Discrete (fst B) → (x y : fst B) → Dec (fst right x ≡ fst right y)
      compare eq x y with eq x y
      ... | yes t = yes (cong (fst right) t)
      ... | no t = no (λ p → t (mono p))

  abstract
    lower : (m n k : ℕ) → Discrete (fst B) → Lower {B} n d →
      (a : Family m (fst A)) → ((i : Fin m) → Period (2 ^ k) A (fst a i)) →
      Lower {G} (n · m) c
    lower m n k eq u a order = through d c right read
      (λ x → cong fst (retEq (fst e) (X.1g , x))) 1 n m (V.mono (isMono→isInjective right mono))
      (λ _ x y → compare eq (fst x) (fst y))
      (subst (λ z → Lower {B} z d) (sym (·-identityˡ n)) u) a
      (λ i → T.∣ fst left (fst a i) , cong fst (retEq (fst e) (fst a i , Y.1g)) ,
        k , send {n = 2 ^ k} left _ (order i) ∣₁)
