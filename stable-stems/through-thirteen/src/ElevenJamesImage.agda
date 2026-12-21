{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenJamesImage where

-- The two James values give the actual quotient map on the five-sphere.
-- With the indicated scalings the chosen generator goes to (E²a, α₁).
-- This computes the values on every class and for every compatible h.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×; _×_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.Projection using (G)
open import StemSeven.Parity using (double)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import UnstableClient using (third-stem)
open import FiveFibre using (James; Agreement)
open import EleventhDescent using (A)
open import ElevenCubic using (D; target)
open import ElevenResidue using (C)
open import ElevenSixths using (doubles; transfer; sixth)
open import ElevenStability using (Stable; stabilize)
open import ElevenLowChoices using (module Higher; FiveChoice; five-exists)
open import ElevenCanonical using (candidate)
open import ElevenComplete using (Root; roots)
open import OctonionicInvolution using (a; twice; stable)
import ElevenCubic as J₃
import BinaryJamesFour as J₂
import BetaOne as B
import FourthJamesLive
import ElevenQuadratic as Q
import ElevenLowExponent
import ElevenJamesResidue
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no; EquivPresDiscrete)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import MarkedSeventh using (seventh-stem)
import ElevenComplete
import ElevenResidue
import SevenPrimary
import CyclicImagePair
open IsGroupHom

opaque
  b : fst G
  b = fst double ∣ a ∣₂

  b-value : b ≡ fst double ∣ a ∣₂
  b-value = refl

  b-two : Period 2 G b
  b-two = send {n = 2} double ∣ a ∣₂ twice

  b-live : ¬ (b ≡ 1π' 16)
  b-live = stable

  sample : (h : James) → Agreement h →
    T.∥ Σ[ x ∈ fst A ] (¬ Period 252 A x) × (fst (J₂.H h) x ≡ b) ∥₁
  sample h e = T.map (λ p → Q.With.x p , Q.With.full-order-at-two p , Q.With.read p h e) Q.inhabited

private
  recover : {P : Type₀} → Dec P → ¬ (¬ P) → P
  recover (yes p) _ = p
  recover (no t) f = Empty.rec (f t)

opaque
  on-five : GroupHom A C
  on-five = ElevenResidue.on-five

  on-five-agrees : (x : fst A) → fst on-five x ≡ fst ElevenResidue.on-five x
  on-five-agrees x = refl

  onto-five : Cubical.Algebra.Group.Morphisms.isSurjective on-five
  onto-five = ElevenResidue.onto-five

  exact-five : (x : fst A) → isInKer on-five x → Period 84 A x
  exact-five = ElevenResidue.exact-five

  zero-five : (x : fst A) → Period 84 A x → isInKer on-five x
  zero-five = ElevenResidue.zero-five

module Pair = CyclicImagePair.Pair on-five onto-five b target
  b-two (B.three 8) b-live (B.nonzero 8)

read : GroupHom A Pair.target
read = compGroupHom on-five Pair.encode

module Image = Pair.Read read (λ _ → refl)

chart : GroupEquiv C (imGroup read)
chart = Image.chart

opaque
  generator : fst (fst (fst chart) fone) ≡ (b , target)
  generator = Image.mark

  vanishes : (x : fst A) → Period 84 A x → isInKer read x
  vanishes x p = cong (fst Pair.encode) (zero-five x p) ∙ pres1 (snd Pair.encode)

  exact : (x : fst A) → isInKer read x → Period 84 A x
  exact x p = exact-five x (Image.reflects x p)

private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd G)
  module Z = GroupStr (snd D)
  s = Torsion.scale A (π'-comm 14 {A = S₊∙ 5})

  module Binary (h : James) (e : Agreement h) where
    module J = FourthJamesLive.On h e
    f = compGroupHom (s 63) (J₂.H h)

    opaque
      order : (x : fst A) → Period 2 G (fst f x)
      order x = sym (homPresℤ· (J₂.H h) (pos 63 ℤ[ A ]· x) (pos 2)) ∙ T.rec (Y.is-set _ _)
        (λ { (v , t) → cong (fst (J₂.H h)) (sym t) ∙ J.kills v })
        (ElevenLowExponent.reaches-four x)

      stable-vanishing : (x : fst A) → Period 84 A x → isInKer f x
      stable-vanishing x p = recover
        (EquivPresDiscrete (fst (seventh-stem 0)) (discreteFin {240}) (fst f x) Y.1g)
        (λ u → ElevenJamesResidue.detects-two x T.∣ h , e , u ∣₁
          (multiply A x 3 84 ∙ cong (pos 3 ℤ[ A ]·_) p ∙ rUnitℤ· A _))

      kill : (x : fst A) → isInKer on-five x → isInKer f x
      kill x p = stable-vanishing x (exact-five x p)

    opaque
      detects : T.∥ Σ[ x ∈ fst A ] (¬ Period 3 C (fst on-five x)) × (fst f x ≡ b) ∥₁
      detects = T.map (λ { (x , p , t) → x , (λ v → p (multiply A x 84 3
        ∙ exact-five (pos 3 ℤ[ A ]· x) (homPresℤ· on-five x (pos 3) ∙ v))) ,
        homPresℤ· (J₂.H h) x (pos 63)
          ∙ cong (pos 63 ℤ[ G ]·_) t
          ∙ sym (Y.·IdR _) ∙ snd (inverse 2 63 1 31 refl) G b b-two }) (sample h e)

    module F = CyclicImagePair.Binary on-five onto-five f kill order b detects

opaque
  quadratic : (h : James) → Agreement h → (x : fst A) →
    fst (J₂.H h) (pos 63 ℤ[ A ]· x) ≡ fst (fst read x)
  quadratic = Binary.F.reads

private
  module Cubic where
    f = compGroupHom (s 112) J₃.H

    -- The transfer doubles every class. A class killed by 84 has
    -- stable image divisible by six, so its 112-fold multiple comes
    -- from a multiple of 336. This vanishes in the third stem.
    opaque
      kill : (x : fst A) → isInKer on-five x → isInKer f x
      kill x p = T.rec (Z.is-set _ _) (λ w →
        let u = Chart.divide 503 Stable (ElevenComplete.chart candidate w) 83 6 refl
              (fst stabilize x) (send {n = 84} stabilize x (exact-five x p))
            y = fst transfer (fst u)
        in cong (fst J₃.H) (multiply A x 56 2
             ∙ cong (pos 56 ℤ[ A ]·_) (sym (doubles x)
               ∙ cong (fst transfer) (sym (snd u)) ∙ homPresℤ· transfer (fst u) (pos 6))
             ∙ sym (multiply A y 56 6))
           ∙ homPresℤ· J₃.H y (pos 336) ∙ multiply D (fst J₃.H y) 14 24
           ∙ cong (pos 14 ℤ[ D ]·_) (Chart.period 23 D (third-stem 8) _)
           ∙ rUnitℤ· D _) roots

      binary : (t : FiveChoice) → Period 112 A (fst t)
      binary (x , p) = multiply A x 56 2 ∙ cong (pos 56 ℤ[ A ]·_)
        (sym (doubles x) ∙ cong (fst transfer) p)
        ∙ multiply A (fst transfer (fst candidate)) 7 8
        ∙ cong (pos 7 ℤ[ A ]·_) (send {n = 8} transfer (fst candidate) (ElevenComplete.Two.eight candidate))
        ∙ rUnitℤ· A _

      seventh : Period 112 A SevenPrimary.Five.element
      seventh = multiply A _ 16 7 ∙ cong (pos 16 ℤ[ A ]·_) (snd SevenPrimary.Five.mark)
        ∙ rUnitℤ· A _

      evaluates : (w : Root) → (t : FiveChoice) → fst f (Higher.x w t) ≡ target
      evaluates w t = cong (fst J₃.H) (pres· (snd (s 112)) (fst t) _
        ∙ cong₂ X._·_ (binary t) (pres· (snd (s 112)) (fst (fst w)) _
          ∙ cong (pos 112 ℤ[ A ]· fst (fst w) X.·_) seventh ∙ X.·IdR _) ∙ X.·IdL _)
        ∙ homPresℤ· J₃.H (fst (fst w)) (pos 112)
        ∙ cong (pos 112 ℤ[ D ]·_) (snd (fst w))
        ∙ sym (Z.·IdR _) ∙ snd (inverse 3 112 1 37 refl) D target (B.three 8)

    module F = CyclicImagePair.Factor on-five onto-five f kill

    opaque
      mark : fst F.hom fone ≡ target
      mark = T.rec2 (Z.is-set _ _) (λ w t →
        let x = Higher.x w t
            q = on-five-agrees x ∙ ElevenResidue.mark (x , sixth w x (Higher.mark w t))
        in cong (fst F.hom) (sym q) ∙ F.along x ∙ evaluates w t) roots five-exists

opaque
  cubic : (x : fst A) → fst J₃.H (pos 112 ℤ[ A ]· x) ≡ snd (fst read x)
  cubic x = Cubic.F.reads x ∙ cong (pos (fst (fst on-five x)) ℤ[ D ]·_) Cubic.mark

  geometric : (h : James) → Agreement h → (x : fst A) →
    (fst (J₂.H h) (pos 63 ℤ[ A ]· x) , fst J₃.H (pos 112 ℤ[ A ]· x)) ≡ fst read x
  geometric h e x = ≡-× (quadratic h e x) (cubic x)
