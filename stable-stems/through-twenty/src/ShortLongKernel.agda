{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ShortLongKernel where

-- On C₂ ⊕ C₄ a homomorphism killed by two vanishes if it kills
-- the given short axis and any element of order four. Apply this
-- on four-torsion and then remove an arbitrary odd factor.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Data.Fin.Base using (fone; fzero)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PlaneExtension using (Line; C₄)
open import SplitKernel using (C₂)
open import PrimeTransfer using (Reduced)
import ReducedOddPeriod
import BinaryExponent
open IsGroupHom

a b : fst Line
a = fone , fzero
b = fzero , fone

module Pair {Y : Group₀} (f : GroupHom Line Y)
  (two : (u : fst Line) → Period 2 Y (fst f u)) (first : isInKer f a) where
  private
    module V = GroupStr (snd Y)
    abstract
      shift : (i : fst C₂) (j : fst C₄) → fst f (i , j) ≡ fst f (fzero , j)
      shift i j = ℤ/2-elim {A = λ k → fst f (k , j) ≡ fst f (fzero , j)}
        refl (sym (cong (λ u → fst f (fone , u)) (GroupStr.·IdL (snd C₄) j))
          ∙ pres· (snd f) a (fzero , j) ∙ cong (V._· fst f (fzero , j)) first ∙ V.·IdL _) i

      half : isInKer f (fzero , (2 , tt))
      half = pres· (snd f) b b ∙ cong (fst f b V.·_) (sym (V.·IdR _)) ∙ two b

      third : fst f (fzero , (3 , tt)) ≡ fst f b
      third = pres· (snd f) b (fzero , (2 , tt)) ∙ cong (fst f b V.·_) half ∙ V.·IdR _

      even : (i : fst C₂) → Period 2 Line (i , fzero)
      even = ℤ/2-elim {A = λ k → Period 2 Line (k , fzero)} refl refl
      middle : (i : fst C₂) → Period 2 Line (i , (2 , tt))
      middle = ℤ/2-elim {A = λ k → Period 2 Line (k , (2 , tt))} refl refl
      second : (x : fst Line) → ¬ Period 2 Line x → isInKer f x → isInKer f b
      second (i , 0 , _) h t = Empty.rec (h (even i))
      second (i , 1 , _) h t = sym (shift i fone) ∙ t
      second (i , 2 , _) h t = Empty.rec (h (middle i))
      second (i , 3 , _) h t = sym (shift i (3 , tt) ∙ third) ∙ t
      second (i , 4 , ())

      cover : isInKer f b → (v : fst Line) → isInKer f v
      cover z (i , 0 , _) = shift i _ ∙ pres1 (snd f)
      cover z (i , 1 , _) = shift i _ ∙ z
      cover z (i , 2 , _) = shift i _ ∙ half
      cover z (i , 3 , _) = shift i _ ∙ third ∙ z
      cover z (i , 4 , ())
  abstract
    kills : (x : fst Line) → ¬ Period 2 Line x → isInKer f x → (v : fst Line) → isInKer f v
    kills x h t = cover (second x h t)

module Extend {X Y : Group₀} (c : Comm X) (q : GroupHom X Y)
  (two : (x : fst X) → Period 2 Y (fst q x)) (red : Reduced 4 X) where
  module A = Torsion X c 4
  module Odd = ReducedOddPeriod.On X 2 red
  private
    module V = GroupStr (snd Y)
    project : GroupHom A.group X
    project = fst , makeIsGroupHom (λ _ _ → refl)

    abstract
      unchanged : (k : ℕ) (u : fst X) →
        fst q (pos (suc (2 · k)) ℤ[ X ]· u) ≡ fst q u
      unchanged k u = homPresℤ· q u _ ∙ cong (fst q u V.·_)
        (multiply Y (fst q u) 2 k ∙ BinaryExponent.commute Y 2 k (fst q u) ∙ cong (pos k ℤ[ Y ]·_) (two u)
          ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· Y (pos k)) ∙ V.·IdR _
    module From (e : GroupEquiv Line A.group) (t : isInKer q (fst (fst (fst e) a)))
        (u : fst A.group) (large : ¬ Period 2 X (fst u)) (off : isInKer q (fst u)) where
      f = compGroupHom (GroupEquiv→GroupHom e) project
      i = invEq (fst e) u
      at : fst f i ≡ fst u
      at = cong fst (secEq (fst e) u)
      nonzero : ¬ Period 2 Line i
      nonzero s = large (cong (pos 2 ℤ[ X ]·_) (sym at) ∙ send {n = 2} f i s)
      null : (v : fst Line) → isInKer q (fst f v)
      null = Pair.kills (compGroupHom f q) (λ w → two (fst f w)) t i nonzero
        (cong (fst q) at ∙ off)

      abstract
        all : (x : fst X) → Period 4 X x → isInKer q x
        all x s = cong (fst q) (sym (cong fst (secEq (fst e) (x , s)))) ∙ null _

  abstract
    kills : T.∥ Odd.Finite ∥₁ →
      (e : GroupEquiv Line A.group) → isInKer q (fst (fst (fst e) a)) →
      (u : fst A.group) → ¬ Period 2 X (fst u) → isInKer q (fst u) →
      (x : fst X) → isInKer q x
    kills bound e t u large off x = T.rec (V.is-set _ _) (λ { (k , r) → sym (unchanged k x)
      ∙ From.all e t u large off _ (BinaryExponent.commute X 4 (suc (2 · k)) x ∙ r x) })
      (Odd.odd bound)
