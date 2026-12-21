{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleEvenFactors where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- Complementary estimates for the odd part. The incidence-two,
-- four and eight quotients have exponents dividing 2, 8 and 8.
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StemSeven.NineRunExcision using (up)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import ThreeByThree using (send)
open import CellObstruction using (Degree)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import ScaledExcision using (Small)
import EighthClassification as Eight
import TwelfthStable
import MooreCounts as C
import CirclePairBounds as Pairs
import CircleOddFactors as Odd

module _ where
  two : (u : S₊ 3 → S₊ 3) → Pairs.Incidence 2 u 2 → Small 2 1 (Pairs.Two.A.G u)
  two u = T.rec (isPropImageBound 1 (pos 2 ℤ[ A.G ]·_)) λ { (p , q) → C.constant {G = A.G} _
    (A.L.bound 1 2 low (Pairs.Two.Based.B.high u p q)) }
    where
    module A = Pairs.Two.A u
    low : (x : π' 28 (S₊∙ 16)) → pos 1 ℤ[ A.G ]· fst A.b x ≡ 1π' 28
    low x = A.Z.·IdR _ ∙ cong (fst A.b) (isContr→isProp (TwelfthStable.stable 2) x (1π' 28))
      ∙ pres1 (snd A.b)

  four : (u : S₊ 7 → S₊ 7) → Pairs.Incidence 6 u 4 → Small 8 1 (Pairs.Four.A.G u)
  four u = T.rec (isPropImageBound 1 (pos 8 ℤ[ A.G ]·_)) λ { (p , q) → C.constant {G = A.G} _
    (A.L.bound 2 4 low (Pairs.Four.Based.B.high u p q)) }
    where
    module A = Pairs.Four.A u
    F = ℤGroup/ 2
    bit : (x : fst F) → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)
    bit = ℤ/2-elim {A = λ x → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)} refl refl
    eq = Eight.eighth-stem 10
    both : (x : π' 28 (S₊∙ 20)) → pos 2 ℤ[ π'Gr 27 (S₊∙ 20) ]· x ≡ 1π' 28
    both x = let v = invEq (fst eq) x in
      cong (pos 2 ℤ[ π'Gr 27 (S₊∙ 20) ]·_) (sym (secEq (fst eq) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom eq) v (≡-× (bit (fst v)) (bit (snd v)))
    low : (x : π' 28 (S₊∙ 20)) → pos 2 ℤ[ A.G ]· fst A.b x ≡ 1π' 28
    low x = send {n = 2} A.b x (both x)

  six : (u : S₊ 11 → S₊ 11) → Pairs.Incidence 10 u 6 → Small 6 1 (Pairs.Six.A.G u)
  six u = T.rec (isPropImageBound 1 (pos 6 ℤ[ A.G ]·_)) λ { (p , q) → C.constant {G = A.G} _
    (A.L.bound 1 6 low (Pairs.Six.Based.B.high u p q)) }
    where
    module A = Pairs.Six.A u
    low : (x : π' 28 (S₊∙ 24)) → pos 1 ℤ[ A.G ]· fst A.b x ≡ 1π' 28
    low x = A.Z.·IdR _ ∙ cong (fst A.b) (isContr→isProp (fourth-stem 18) x (1π' 28))
      ∙ pres1 (snd A.b)

  eight : (u : S₊ 15 → S₊ 15) → Pairs.Incidence 14 u 8 → Small 8 1 (Pairs.Eight.A.G u)
  eight u = T.rec (isPropImageBound 1 (pos 8 ℤ[ A.G ]·_)) λ { (p , q) → C.constant {G = A.G} _
    (A.L.bound 8 1 (Pairs.Eight.Based.B.low u p q)
      (λ _ _ → isContr→isProp (connected-pi'-contractible {A = S₊∙ 28} 26 (sphereConnected 28)) _ _)) }
    where
    module A = Pairs.Eight.A u

module Six (u : S₊ 11 → S₊ 11) where
  module A = Pairs.Six.A u
  open A.L using (δ; r; a)
  open A using (module Q; module O; G; H; b)
  module Upper = C.Cyclic 2 8 23 refl (third-stem 19)

  times : (Σ[ y ∈ fst H ] isInKer r y) → fst H
  times v = pos 2 ℤ[ H ]· fst v

  abstract
    pull : (x : fst G) → T.∥ Σ[ v ∈ Σ[ y ∈ fst H ] isInKer r y ]
      fst a (times v) ≡ fst δ (pos 2 ℤ[ G ]· x) ∥₁
    pull x = T.map (λ { (v , t) → (v , A.L.square v ∙ cong (fst (Q.fib→A 26)) t
      ∙ Q.Im-B→fib⊂Ker-fib→A 26 _ T.∣ x , refl ∣₁) ,
      homPresℤ· a v (pos 2) ∙ cong (pos 2 ℤ[ π'Gr 26 Q.fib ]·_) t ∙ sym (homPresℤ· δ x (pos 2)) })
      (post-surjective 26 O.rim (isConnectedFun≤ 28 47 _ (19 , refl) O.connected) (fst δ x))

    count : Pairs.Incidence 10 u 6 → Small 2 3 G
    count c l f = T.map (λ { (label , eq) → label , λ i j h → Odd.Six.mono u (eq i j h) }) (read l f)
      where
      read : ImageBound 3 (fst δ ∘ (pos 2 ℤ[ G ]·_))
      read = T.rec (isPropImageBound 3 (fst δ ∘ (pos 2 ℤ[ G ]·_))) (λ { (p , q) → image-via (fst δ ∘ (pos 2 ℤ[ G ]·_)) (fst a ∘ times) pull
        (image-postcompose times (fst a) (Upper.top times
          (λ { (y , t) → sym (multiply H y 3 2) ∙ Pairs.Six.Based.B.high u p q y t }))) }) c
