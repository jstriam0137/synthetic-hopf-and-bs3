{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BoundaryConverse where

open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.CyclicCoordinateBound using (modulo)
import StemSeven.JamesTop as J
import StemSeven.JamesKernel as K
import StemSeven.JamesDescent as D

private
  module WordResidue where
    -- The relative integer modulo three survives realization of the word.
    -- This uses the whole kernel of realization and injectivity of the
    -- forgetful map. An attaching relation of degree three alone would
    -- give only the opposite implication.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Fin.Base using (toℕ-injective)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import StemSeven.JamesInteger
    open import StemSeven.JamesCoefficient using (absolute)
    import StemSeven.JamesAttaching as A
    import StemSeven.JamesCyclicImage as Cyclic
    import StemSeven.OddKernel as Odd

    M = ℤGroup/ 3
    module W = GroupStr (snd M)
    m : GroupHom G M
    m = compGroupHom number (modulo 2)
    read = compGroupHom word D.double

    private
      zero : (z : ℤ) → abs z ≡ 3 → isInKer (modulo 2) z
      zero (pos n) p = cong (λ l → fst (modulo 2) (pos l)) p ∙ toℕ-injective {k = 3} refl
      zero (negsuc n) p = cong (λ l → fst (modulo 2) (negsuc l)) (cong (λ { 0 → 0 ; (suc l) → l }) p)
        ∙ toℕ-injective {k = 3} refl

      four : (x : fst M) → pos 4 ℤ[ M ]· x ≡ x
      four (0 , _) = toℕ-injective {k = 3} refl
      four (1 , _) = toℕ-injective {k = 3} refl
      four (2 , _) = toℕ-injective {k = 3} refl
      four (suc (suc (suc _)) , ())

    module On (e : isContr (π' 11 (S₊∙ 7))) where
      private
        L : K.Lifts
        L = fst (A.unique e)
        a : fst G
        a = fst L
        stage = π'Gr 10 J.J₂.stage

        multiple : (v : fst G) (k : ℤ) → k ℤ[ stage ]· K.generator ≡ fst project-hom v
          → isInKer m v
        multiple v k eq = cong (fst m) (sym lift) ∙ homPresℤ· m a k
          ∙ cong (k ℤ[ M ]·_) (zero (fst number a) (absolute L)) ∙ rUnitℤ· M k
          where
          lift : k ℤ[ G ]· a ≡ v
          lift = isInjective→isMono project-hom (K.project-injective e)
            (homPresℤ· project-hom a k ∙ cong (k ℤ[ stage ]·_) (K.over L) ∙ eq)

      abstract
        word-zero : (v : fst G) → isInKer word v → isInKer m v
        word-zero v p = T.rec (W.is-set _ _) (λ { (k , q) → multiple v k q })
          (K.span (fst project-hom v) p)

        read-zero : (v : fst G) → isInKer read v → isInKer m v
        read-zero v p = sym (homPresℤ· m v (pos 4) ∙ four (fst m v))
          ∙ word-zero (pos 4 ℤ[ G ]· v)
            (homPresℤ· word v (pos 4) ∙ Odd.kernel (fst word v) p)

      open Cyclic.Argument read m read-zero public using (transfer)

-- A hypothetical degree-one lift yields a genuine obstruction to
-- sixfold desuspension, even after multiplication by sixteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Homotopy.Group.Base using (π')
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesThirdCell using (boundary; Nonzero)
open import StemSeven.FromThree using (S)
open import StemSeven.Projection using (Projection; SphereFibre; G)
open import StemSeven.SixKernel using (E; first)
open WordResidue using (m; M; read)
open import StemSeven.SixBound using (module C)

import StemSeven.Parity as P
import StemSeven.JamesInteger as I
import StemSeven.JamesBottomCollapse as B

Descent : Type₀
Descent = (g : fst G) → isInIm E (pos 16 ℤ[ G ]· g)

module Q = GroupStr (snd C.Q)
NoThree : Type₀
NoThree = (u : fst C.Q) → pos 3 ℤ[ C.Q ]· u ≡ Q.1g → u ≡ Q.1g

private
  open IsGroupHom
  target : GroupHom I.G G
  target = compGroupHom read P.double

  over : (z : fst S) → fst read (fst I.bottom (fst first z)) ≡ fst (StemSeven.SixKernel.four) z
  over z = cong (fst D.double) (cong (fst J.Real.realize) (K.on-bottom (fst first z))
    ∙ J.Real.realize-bottom (fst first z))

  coords : isInKer boundary I.u → T.∥ Σ[ v ∈ fst I.G ] fst I.number v ≡ pos 1 ∥₁
  coords p = T.map (λ { (v , r) → v , cong (fst (fst I.degree)) r ∙ I.normalized })
    (B.L.Ker-B→fib⊂Im-A→B 9 I.u p)

  quotient-zero : (g : fst G) → isInIm E (pos 16 ℤ[ G ]· g) →
    pos 16 ℤ[ C.Q ]· fst C.project g ≡ Q.1g
  quotient-zero g r = sym (homPresℤ· C.project g (pos 16)) ∙ C.kills _ r

module On (e : isContr (π' 11 (S₊∙ 7))) (h : Projection) (s : SphereFibre h) where
  private
    module V = P.On h s
    module R = WordResidue.On e

  abstract
    obstruct : (v : fst I.G) → fst I.number v ≡ pos 1 →
      ¬ isInIm E (pos 16 ℤ[ G ]· fst target v)
    obstruct v one r = T.rec isProp⊥ (λ { (z , eq) → snotz (cong fst (impossible z eq)) }) r
      where
      impossible : (z : fst S) → fst E z ≡ pos 16 ℤ[ G ]· fst target v →
        pos 16 ℤ[ M ]· fst (modulo 2) (pos 1) ≡ WordResidue.W.1g
      impossible z eq = cong (λ a → pos 16 ℤ[ M ]· fst (modulo 2) a) (sym one)
        ∙ sym (homPresℤ· m v (pos 16))
        ∙ R.transfer (pos 16 ℤ[ I.G ]· v) (fst I.bottom (fst first z))
          (isInjective→isMono P.double V.mono
            (homPresℤ· target v (pos 16) ∙ sym eq ∙ cong (fst P.double) (sym (over z))))
        ∙ cong (fst (modulo 2)) (I.vanishes _ T.∣ fst first z , refl ∣₁)
        ∙ pres1 (snd (modulo 2))

    necessary : Descent → Nonzero
    necessary down p = T.rec isProp⊥ (λ { (v , one) → obstruct v one (down (fst target v)) }) (coords p)

    iff : (Nonzero → Descent) → Nonzero ≃ Descent
    iff up = propBiimpl→Equiv (isPropΠ (λ _ → isProp⊥)) (isPropΠ (λ _ → T.squash₁)) up necessary
