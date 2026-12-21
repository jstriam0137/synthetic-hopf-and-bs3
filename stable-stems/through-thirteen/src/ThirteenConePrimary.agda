{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenConePrimary where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective; isMono; isSurjective; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (times; cancel; coprime)
open IsGroupHom

open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Data.Sigma using (≡-×)
open import ThirteenOdd using (cc)
open import ThirteenJames using (Stable)
open import ThirteenOddSurjection using (period; bottom-period)
open import ThirteenPrimary using (module Binary)
open import NuConeExact using (Nine; Cone; top; bottom; kernel; onward)
open import NuConeChoice using (include; retract)
import NineClassification as N
import ThirteenCollapse
import ProductLift

-- The unknown summand is literally the same binary group on both
-- sides of the cofiber sequence. The top projection has its chosen
-- section and bottom restricts to an injection on the binary group.
binary : GroupHom Binary.group Cone
binary = (λ x → fst bottom (fst x)) , makeIsGroupHom (λ x y → pres· (snd bottom) (fst x) (fst y))

private
  module X = GroupStr (snd Stable)
  module Y = GroupStr (snd Cone)
  module V = GroupStr (snd Nine)
  abstract
    triple : (x : fst Stable) → Period 3 Stable (fst Binary.scale x)
    triple x = period _ (transport (ThirteenCollapse.S.exact _)
      (homPresℤ· bottom x (pos (2 ^ 15)) ∙ bottom-period x))

    undo : (n k : ℕ) → suc n ≡ k · 3 → (y : fst Stable) → Period 3 Stable y →
      y X.· (pos n ℤ[ Stable ]· y) ≡ X.1g
    undo n k s y p = cong (λ j → pos j ℤ[ Stable ]· y) s ∙ multiply Stable y k 3
      ∙ cong (pos k ℤ[ Stable ]·_) p ∙ rUnitℤ· Stable (pos k)

    -- 2¹⁵ + 1 = 3 · 10923.
    correction : (x : fst Stable) → Period (2 ^ 15) Stable (x X.· fst Binary.scale x)
    correction x = pres· (snd Binary.scale) x (fst Binary.scale x)
      ∙ undo (2 ^ 15) 10923 refl _ (triple x)

    covers : (x : fst Cone) → isInKer top x → isInIm binary x
    covers x p = T.map (λ { (v , t) → (v X.· fst Binary.scale v , correction v) ,
      pres· (snd bottom) v _ ∙ cong₂ Y._·_ t
        (homPresℤ· bottom v (pos (2 ^ 15)) ∙ bottom-period v) ∙ Y.·IdR _ })
      (transport (kernel x) p)

    bit : (x : fst (ℤGroup/ 2)) → Period 2 (ℤGroup/ 2) x
    bit = ℤ/2-elim {A = Period 2 (ℤGroup/ 2)} refl refl

    bits : (x : fst Nine) → Period 2 Nine x
    bits x = T.rec (V.is-set _ _) (λ e →
      let u = invEq (fst e) x in
      cong (pos 2 ℤ[ Nine ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u
        (≡-× (bit (fst u)) (≡-× (bit (fst (snd u))) (bit (snd (snd u)))))) (N.classified 8)

abstract
  injective : isInjective binary
  injective (x , q) t = kerGroup≡ Binary.scale (coprime Stable 1 15 x
    (period x (transport (ThirteenCollapse.S.exact x) t)) q)

private
  module Result = ProductLift.Split cc top include binary (λ x p → sym (retract x) ∙ p)
    injective (λ i → onward (fst i)) covers (λ x → T.∣ fst top x , retract _ ∣₁)

chart : GroupEquiv (DirProd Nine Binary.group) Cone
chart = Result.chart

abstract
  exponent : (x : fst Cone) → Period (2 ^ 15) Cone x
  exponent x = let e = fst chart
                   (a , b) = invEq e x
                   scale = Torsion.scale Cone cc (2 ^ 15)
    in cong (fst scale) (sym (secEq e x))
      ∙ pres· (snd scale) (fst include a) (fst bottom (fst b))
      ∙ cong₂ Y._·_ (send {n = 2 ^ 15} include a
        (multiply Nine a 16384 2 ∙ cong (pos 16384 ℤ[ Nine ]·_) (bits a)
          ∙ rUnitℤ· Nine (pos 16384))) (bottom-period (fst b))
      ∙ Y.·IdR _

  odd-zero : (r : ℕ) (x : fst Cone) → Period (suc (2 · r)) Cone x → x ≡ Y.1g
  odd-zero r x p = coprime Cone r 15 x p (exponent x)
