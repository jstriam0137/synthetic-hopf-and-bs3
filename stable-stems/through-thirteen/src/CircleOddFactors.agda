{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleOddFactors where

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

-- Tripling makes the incidence-three quotient invisible and
-- reduces the incidence-six quotient to at most two values.
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Morphisms using (isMono)
open import StemSeven.NineRunExcision using (up)
open import StemSeven.TorsionTransfer using (inverse)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem)
open import ThreeByThree using (send)
open import CellObstruction using (Degree)
open import HopfKernel.AttachmentKernel using (post-surjective)
import NineClassification as N
import MooreCounts as C
import CirclePairBounds as Pairs

module Three (u : S₊ 5 → S₊ 5) where
  module A = Pairs.Three.A u
  F = ℤGroup/ 2
  bit : (x : fst F) → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)
  bit = ℤ/2-elim {A = λ x → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)} refl refl
  abstract
    nine : (x : fst A.H) → pos 2 ℤ[ A.H ]· x ≡ 1π' 27
    nine x = T.rec (ST.squash₂ _ _) (λ e →
      let v = invEq (fst e) x in
      cong (pos 2 ℤ[ A.H ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) v
        (≡-× (bit (fst v)) (≡-× (bit (fst (snd v))) (bit (snd (snd v)))))) (N.classified 7)

  module Based (p : u (ptSn 5) ≡ ptSn 5) (q : Degree 4 (u , p) 3) where
    module B = Pairs.Three.Based.B u p q
    abstract
      killed : (x : fst A.G) → pos 3 ℤ[ A.G ]· x ≡ 1π' 28
      killed = A.L.bound 3 1 B.low (λ y z → A.V.·IdR y ∙ sym (snd (inverse 2 3 1 1 refl) A.H y (nine y))
        ∙ cong (pos 1 ℤ[ A.H ]·_) (B.high y z) ∙ rUnitℤ· A.H (pos 1))

  count : Pairs.Incidence 4 u 3 → ImageBound 1 (pos 3 ℤ[ A.G ]·_)
  count = T.rec (isPropImageBound _ _) λ { (p , q) → C.constant {G = A.G} _ (Based.killed p q) }

module Six (u : S₊ 11 → S₊ 11) where
  module A = Pairs.Six.A u
  open A.L using (δ; r; a)
  open A using (module Q; module O; G; H; b)
  module Upper = C.Cyclic 1 12 23 refl (third-stem 19)

  abstract
    mono : isMono δ
    mono = isInjective→isMono δ (λ x z → T.rec (ST.squash₂ _ _) (λ { (v , t) →
      sym t ∙ cong (fst b) (isContr→isProp (fourth-stem 18) v (1π' 28))
        ∙ pres1 (snd b) }) (Q.Ker-B→fib⊂Im-A→B 26 x z))

    pull : (x : fst G) → T.∥ Σ[ v ∈ Σ[ y ∈ fst H ] isInKer r y ]
      fst a (pos 3 ℤ[ H ]· fst v) ≡ fst δ (pos 3 ℤ[ G ]· x) ∥₁
    pull x = T.map (λ { (v , t) → (v , A.L.square v ∙ cong (fst (Q.fib→A 26)) t
      ∙ Q.Im-B→fib⊂Ker-fib→A 26 _ T.∣ x , refl ∣₁) ,
      homPresℤ· a v (pos 3) ∙ cong (pos 3 ℤ[ π'Gr 26 Q.fib ]·_) t ∙ sym (homPresℤ· δ x (pos 3)) })
      (post-surjective 26 O.rim (isConnectedFun≤ 28 47 _ (19 , refl) O.connected) (fst δ x))

  module Based (p : u (ptSn 11) ≡ ptSn 11) (q : Degree 10 (u , p) 6) where
    module B = Pairs.Six.Based.B u p q
    times : (Σ[ y ∈ fst H ] isInKer r y) → fst H
    times v = pos 3 ℤ[ H ]· fst v
    abstract
      read : ImageBound 2 (fst δ ∘ (pos 3 ℤ[ G ]·_))
      read = image-via _ (fst a ∘ times) pull (image-postcompose times (fst a)
        (Upper.top times (λ { (y , t) → sym (multiply H y 2 3) ∙ B.high y t })))

      count : ImageBound 2 (pos 3 ℤ[ G ]·_)
      count l f = T.map (λ { (label , eq) → label , λ i j h → mono (eq i j h) }) (read l f)

  count : Pairs.Incidence 10 u 6 → ImageBound 2 (pos 3 ℤ[ G ]·_)
  count = T.rec (isPropImageBound _ _) λ { (p , q) → Based.count p q }
