{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimeTransfer where

-- Transfer bounded p-torsion using the lifting square for multiplication.
-- No global finiteness hypothesis on the groups is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Functions.Surjection using (isSurjection; isEmbedding×isSurjection→isEquiv)
open import Cubical.Functions.Embedding using (injEmbedding)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MultipleLift using (Divides)
open IsGroupHom

Reduced : ℕ → Group₀ → Type₀
Reduced p A = (x : fst A) → pos p ℤ[ A ]· (pos p ℤ[ A ]· x) ≡ GroupStr.1g (snd A) →
  pos p ℤ[ A ]· x ≡ GroupStr.1g (snd A)

module Powers (p : ℕ) (A : Group₀) (small : Reduced p A) where
  private module M = GroupStr (snd A)

  abstract
    reduce : (k : ℕ) (x : fst A) → pos (p ^ k) ℤ[ A ]· x ≡ M.1g → pos p ℤ[ A ]· x ≡ M.1g
    reduce zero x e = cong (pos p ℤ[ A ]·_) (sym (M.·IdR x) ∙ e) ∙ rUnitℤ· A (pos p)
    reduce (suc k) x e = small x (reduce k (pos p ℤ[ A ]· x)
      (sym (multiply A x (p ^ k) p) ∙ cong (λ j → pos j ℤ[ A ]· x) (·-comm (p ^ k) p) ∙ e))

module Along (p : ℕ) {A B : Group₀} (ca : Comm A) (cb : Comm B)
  (f : GroupHom A B) (lift : Divides p f) (small : Reduced p A) where
  module X = Torsion A ca p
  module Y = Torsion B cb p
  private
    module M = GroupStr (snd A)
    module N = GroupStr (snd B)

  hom = At.restriction ca cb f p

  abstract
    reflect : (x : fst A) → fst X.scale x ≡ M.1g → fst f x ≡ N.1g → x ≡ M.1g
    reflect x r e = T.rec (M.is-set _ _) (λ { (v , q , _) →
      sym q ∙ small v (cong (fst X.scale) q ∙ r) })
      (lift x N.1g (pres1 (snd Y.scale) ∙ sym e))

    inject : isInjective hom
    inject x e = kerGroup≡ X.scale (reflect (fst x) (snd x) (cong fst e))

    onto : isSurjection (fst hom)
    onto y = T.map (λ { (v , q , r) → (v , q) , kerGroup≡ Y.scale r })
      (lift M.1g (fst y) (snd y ∙ sym (pres1 (snd f))))

    target : Reduced p B
    target y r = T.rec (N.is-set _ _) (λ { (x , q , e) →
      sym e ∙ cong (fst f) (T.rec (M.is-set _ _) (λ { (v , u , _) →
        sym u ∙ small v (cong (fst X.scale) u ∙ q) }) (lift x y (sym e)))
      ∙ pres1 (snd f) })
      (lift M.1g (fst Y.scale y) (r ∙ sym (pres1 (snd f))))

  open Powers p B target public

  equivalence : GroupEquiv X.group Y.group
  equivalence = (fst hom , isEmbedding×isSurjection→isEquiv
    (injEmbedding (GroupStr.is-set (snd Y.group)) (isInjective→isMono hom inject) , onto)) , snd hom
