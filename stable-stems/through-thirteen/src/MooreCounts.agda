{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreCounts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos; ℤ)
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

-- A finite family of powers of an element killed by d has at most
-- d values, even if equality in the surrounding group is undecidable.
open import StemThree.CyclicCoordinateBound using (coordinate-bound)
open import Cubical.Data.Fin.Base using (fzero)

module _ {X : Type₀} {G : Group₀} (f : X → fst G) where
  constant : ((x : X) → f x ≡ GroupStr.1g (snd G)) → ImageBound 1 f
  constant h l g = T.∣ (λ _ → fzero) , (λ i j _ → h (g i) ∙ sym (h (g j))) ∣₁

module _ {X : Type₀} {G : Group₀} (f : X → fst G) where
  generated : (n : ℕ) (u : fst G) →
    pos (suc n) ℤ[ G ]· u ≡ GroupStr.1g (snd G) →
    ((x : X) → T.∥ Σ[ k ∈ ℤ ] k ℤ[ G ]· u ≡ f x ∥₁) →
    ImageBound (suc n) f
  generated n u p h = image-via f (fst pow)
    h
    (subst (λ m → ImageBound m (fst pow)) (·-identityʳ (suc n))
      (coordinate-bound pow idGroupHom n (pos (suc n)) refl p
        (constant {G = G} _ (λ { (z , e) → cong (fst pow) e }))))
    where
    pow : GroupHom ℤGroup G
    pow = (_ℤ[ G ]· u) , makeIsGroupHom (distrℤ· G u)

-- Two estimates for a cyclic group of order d·r. An outgoing map
-- annihilating d-multiples sees at most d classes. The subgroup
-- killed by d is contained in the multiples of r.
module Cyclic {A : Group₀} (d r k : ℕ) (eq : suc d · r ≡ suc k)
    (chart : GroupEquiv (ℤGroup/ suc k) A) where
  module C = Chart k A chart
  private module U = GroupStr (snd A)
  u = C.generator
  index = invEq (fst chart)

  abstract
    bottom : {G : Group₀} (f : GroupHom A G) →
      ((x : fst A) → pos (suc d) ℤ[ G ]· fst f x ≡ GroupStr.1g (snd G)) →
      ImageBound (suc d) (fst f)
    bottom {G} f t = generated {G = G} (fst f) d (fst f u) (t u) λ x →
      T.∣ pos (fst (index x)) , sym (homPresℤ· f u (pos (fst (index x)))) ∙ cong (fst f) (C.generates x) ∣₁

    top : {X : Type₀} (g : X → fst A) →
      ((x : X) → pos (suc d) ℤ[ A ]· g x ≡ U.1g) → ImageBound (suc d) g
    top g t = generated {G = A} g d (pos r ℤ[ A ]· u)
      (sym (multiply A u (suc d) r) ∙ cong (λ j → pos j ℤ[ A ]· u) eq ∙ C.period u)
      (λ x → let v , e = C.divide d r eq (g x) (t x)
                 j = fst (index v)
             in T.∣ pos j , sym (multiply A u j r) ∙ cong (λ m → pos m ℤ[ A ]· u) (·-comm j r)
               ∙ multiply A u r j ∙ cong (pos r ℤ[ A ]·_) (C.generates v) ∙ e ∣₁)
