{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowerCharts where

-- Split off the entire 2-primary summand on S⁵ and S⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupEquiv; invGroupEquiv; idGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module At; inverse; eight)
import StemSeven.CoprimeSplit as CRT
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven; onto-seven)
open import TenthCharts using (Odd; P; five-six; seventeen-seven)
open import JamesOddLower using (period; triple-kernel)
open import NinthTorsion using (B)

Binary = DirProd (ℤGroup/ 8) (ℤGroup/ 2)
Lower = DirProd Binary B

private
  open IsGroupHom
  module H = GroupStr (snd Binary)
  module O = GroupStr (snd Odd)
  module Eight = Chart 7 (ℤGroup/ 8) idGroupEquiv
  module Two = Chart 1 (ℤGroup/ 2) idGroupEquiv
  module Split = CRT.On (A 5) (π'-comm 13 {A = S₊∙ 5})
  module Parts = Split.Split 8 9 (inverse 8 9 1 1 refl)
  module Map = At (π'-comm 13 {A = S₊∙ 5}) (π'-comm 15 {A = S₊∙ 7}) to-seven 8
  module Transfer = Map.Kernel 3 (inverse 8 3 3 1 refl) triple-kernel

  embed : GroupHom Binary P
  fst embed (i , j) = i , j , O.1g
  snd embed = makeIsGroupHom (λ _ _ → ≡-× refl (≡-× refl (sym (O.·IdR _))))

  cut : GroupHom P Binary
  fst cut (i , j , _) = i , j
  snd cut = makeIsGroupHom (λ _ _ → refl)

  odd : GroupHom P Odd
  odd = (λ x → snd (snd x)) , makeIsGroupHom (λ _ _ → refl)

  abstract
    binary : (x : fst Binary) → pos 8 ℤ[ Binary ]· x ≡ H.1g
    binary (i , j) = ≡-× (homPresℤ· left (i , j) (pos 8) ∙ Eight.period i)
      (homPresℤ· right (i , j) (pos 8) ∙ multiply (ℤGroup/ 2) j 4 2
        ∙ cong (pos 4 ℤ[ ℤGroup/ 2 ]·_) (Two.period j) ∙ rUnitℤ· (ℤGroup/ 2) (pos 4))
      where
      left : GroupHom Binary (ℤGroup/ 8)
      left = fst , makeIsGroupHom (λ _ _ → refl)
      right : GroupHom Binary (ℤGroup/ 2)
      right = snd , makeIsGroupHom (λ _ _ → refl)

    clean : (x : fst P) → pos 8 ℤ[ P ]· x ≡ GroupStr.1g (snd P) → fst embed (fst cut x) ≡ x
    clean x p = ≡-× refl (≡-× refl (sym killed))
      where
      forget : GroupHom Odd (A 7)
      forget = fst , makeIsGroupHom (λ _ _ → refl)
      b : fst Odd
      b = fst odd x
      killed : b ≡ O.1g
      killed = kerGroup≡ _ (sym (snd (eight 1) (A 7) (fst b) (snd b))
        ∙ cong (pos (fst (eight 1)) ℤ[ A 7 ]·_) (sym (homPresℤ· forget b (pos 8))
          ∙ cong fst (sym (homPresℤ· odd x (pos 8)) ∙ cong (fst odd) p ∙ pres1 (snd odd)))
        ∙ rUnitℤ· (A 7) (pos (fst (eight 1))))

    transfer : GroupEquiv Map.X.group Map.Y.group
    transfer = Transfer.Cover.equivalence 1 (inverse 8 1 1 0 refl) λ y →
      T.map (λ { (x , e) → x , e ∙ sym (GroupStr.·IdR (snd (A 7)) _) }) (onto-seven y)

  module AtSeven (e : GroupEquiv P (A 7)) where
    up = GroupEquiv→GroupHom e
    down = GroupEquiv→GroupHom (invGroupEquiv e)
    f : fst Binary → fst Map.Y.group
    f x = fst up (fst embed x) ,
      sym (homPresℤ· up _ (pos 8)) ∙ cong (fst up)
        (sym (homPresℤ· embed x (pos 8)) ∙ cong (fst embed) (binary x) ∙ pres1 (snd embed))
        ∙ pres1 (snd up)
    g : fst Map.Y.group → fst Binary
    g y = fst cut (fst down (fst y))
    abstract
      chart : GroupEquiv Binary Map.Y.group
      chart = (f , isoToIsEquiv (iso f g
        (λ y → kerGroup≡ Map.Y.scale (cong (fst up) (clean _
          (sym (homPresℤ· down (fst y) (pos 8)) ∙ cong (fst down) (snd y) ∙ pres1 (snd down)))
            ∙ secEq (fst e) (fst y))) (λ x → cong (fst cut) (retEq (fst e) (fst embed x)))))
        , makeIsGroupHom (λ x y → kerGroup≡ Map.Y.scale (cong (fst up) (pres· (snd embed) x y)
          ∙ pres· (snd up) _ _))

abstract
  five : T.∥ GroupEquiv Lower (A 5) ∥₁
  five = T.map (λ e → compGroupEquiv
    (CRT.product (compGroupEquiv (AtSeven.chart e) (invGroupEquiv transfer)) idGroupEquiv)
    (compGroupEquiv Parts.equivalence (Split.full 72 period))) seventeen-seven

  six : T.∥ GroupEquiv Lower (A 6) ∥₁
  six = T.map (λ e → compGroupEquiv e five-six) five
