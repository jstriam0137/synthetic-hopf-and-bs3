{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereSixteen where

-- In particular, π₁₆ of the degree-sixteen cohomology classifier
-- has no torsion. Keeping the dimension variable avoids expanding
-- the sphere homotopy isomorphism at a large numeral.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Int using (pos; abs; ·lCancel)
open import Cubical.Data.Nat using (ℕ; suc; snotz; _+_; +-comm)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (ℤ·≡·; homPresℤ·; rUnitℤ·; _ℤ[_]·_)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)

module On (n k : ℕ) where
  K : Pointed₀
  K = Tr.∥ S₊ (suc n) ∥ (2 + suc n) , Tr.∣ ptSn (suc n) ∣ₕ

  private
    enter : S₊∙ (suc n) →∙ K
    enter = Tr.∣_∣ₕ , refl
    p = π'∘∙Hom n enter
    G = π'Gr n K
    H = π'Gr n (S₊∙ (suc n))
    integer : GroupHom H ℤGroup
    integer = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ n)

    conn : isConnectedFun (suc n + 2) (fst enter)
    conn = subst (λ i → isConnectedFun i (fst enter)) (+-comm 2 (suc n))
      (truncation-unit-connected (2 + suc n))

    abstract
      cancel : (x : fst H) → pos (suc k) ℤ[ H ]· x ≡ 1π' (suc n) → x ≡ 1π' (suc n)
      cancel x e = isoFunInjective (fst (πₙ'Sⁿ≅ℤ n)) x _
        (·lCancel (pos (suc k)) (fst integer x) (fst integer (1π' (suc n)))
          (ℤ·≡· (pos (suc k)) (fst integer x) ∙ sym (homPresℤ· integer x (pos (suc k)))
            ∙ cong (fst integer) (e ∙ sym (rUnitℤ· H (pos (suc k))))
            ∙ homPresℤ· integer (1π' (suc n)) (pos (suc k))
            ∙ sym (ℤ·≡· (pos (suc k)) (fst integer (1π' (suc n))))) (λ q → snotz (cong abs q)))

  abstract
    free : (x : fst G) → pos (suc k) ℤ[ G ]· x ≡ 1π' (suc n) → x ≡ 1π' (suc n)
    free x e = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
      ∙ cong (fst p) (cancel v (post-injective n enter conn (pos (suc k) ℤ[ H ]· v)
        (homPresℤ· p v (pos (suc k)) ∙ cong (pos (suc k) ℤ[ G ]·_) t ∙ e))) ∙ IsGroupHom.pres1 (snd p) })
      (post-surjective n enter (subst (λ i → isConnectedFun i (fst enter)) (+-comm 1 (suc n))
        (isConnectedFunSubtr (1 + suc n) 1 _ (truncation-unit-connected (2 + suc n)))) x)
