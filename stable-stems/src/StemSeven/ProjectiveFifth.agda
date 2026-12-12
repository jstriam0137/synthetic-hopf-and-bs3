{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveFifth where

-- A line multiple carried to CP⁴ has obstruction killed by 240.
-- The difference vanishes on the line, its fourth power vanishes
-- on CP³, and the remaining obstruction is killed by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; rCancel; rUnit)
open import Cubical.Data.Nat using (ℕ; ·-comm)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.ProjectiveExtension using (module CP; L; obs; power)
open import StemSeven.ProjectiveThree using (power-times)
open import StemSeven.ProjectiveFour using (bottom; OnLine; Result)
open import StemSeven.ProjectiveDifference using (fourth)
open import StemSeven.ProjectiveDouble using (square)
open import StemSeven.ProjectiveAddition using (add; scale)
open import StemSeven.ProjectiveLast using (G; twice)

OnSphere : Type₀
OnSphere = (g : CP.HP 4 → L) → obs 4 (g ∘ square 4) ≡ pos 32 ℤ[ G ]· obs 4 g

private
  module H = GroupStr (snd G)
  commute : (n : ℕ) (x : L) → power n (power 2 x) ≡ power 2 (power n x)
  commute n x = power-times n 2 x ∙ cong (λ k → power k x) (·-comm n 2) ∙ sym (power-times 2 n x)

  compare : OnLine → (v : Result) → (z : CP.HP 1) →
    fst v (square 4 (bottom z)) ≡ power 2 (fst v (bottom z))
  compare line (g , e) z = e (square 1 z)
    ∙ cong (power 56 ∘ power 24) (line z)
    ∙ cong (power 56) (commute 24 _) ∙ commute 56 _
    ∙ cong (power 2) (sym (e z))

  annihilate : (x : fst G) →
    pos 8 ℤ[ G ]· (pos 32 ℤ[ G ]· x) ≡ pos 8 ℤ[ G ]· (pos 2 ℤ[ G ]· x) →
    pos 240 ℤ[ G ]· x ≡ H.1g
  annihilate x p = GroupTheory.·CancelR G (pos 16 ℤ[ G ]· x)
    (sym (distrℤ· G x (pos 240) (pos 16)) ∙ multiply G x 8 32
      ∙ p ∙ sym (multiply G x 8 2) ∙ sym (H.·IdL _))

abstract
  eight : EtaOnto → (d : CP.HP 4 → L) → ((x : CP.HP 1) → d (bottom x) ≡ refl) →
    pos 8 ℤ[ G ]· obs 4 d ≡ H.1g
  eight eta d eq = multiply G (obs 4 d) 2 4 ∙ cong (pos 2 ℤ[ G ]·_) (sym (scale 4 4 d))
    ∙ T.rec (H.is-set _ _) (twice (power 4 ∘ d)) (fourth eta (d ∘ CP.inclusion 3) eq)

  agree : EtaOnto → (f g : CP.HP 4 → L) → ((x : CP.HP 1) → f (bottom x) ≡ g (bottom x)) →
    pos 8 ℤ[ G ]· obs 4 f ≡ pos 8 ℤ[ G ]· obs 4 g
  agree eta f g on-line =
    cong (pos 8 ℤ[ G ]·_) (cong (obs 4) (funExt split) ∙ add 4 d g)
    ∙ ℤ·isHom (pos 8) (Group→AbGroup G (π'-comm 8)) (obs 4 d) (obs 4 g)
    ∙ cong (H._· (pos 8 ℤ[ G ]· obs 4 g)) (eight eta d null) ∙ H.·IdL _
    where
    d : CP.HP 4 → L
    d x = f x ∙ sym (g x)
    split : (x : CP.HP 4) → f x ≡ d x ∙ g x
    split x = rUnit (f x) ∙ cong (f x ∙_) (sym (lCancel (g x))) ∙ assoc (f x) (sym (g x)) (g x)
    null : (x : CP.HP 1) → d (bottom x) ≡ refl
    null x = cong (_∙ sym (g (bottom x))) (on-line x) ∙ rCancel (g (bottom x))

  period : EtaOnto → OnLine → OnSphere → (v : Result) →
    pos 240 ℤ[ G ]· obs 4 (fst v) ≡ 1π' 10
  period eta line degree v = annihilate (obs 4 (fst v))
    (cong (pos 8 ℤ[ G ]·_) (sym (degree (fst v)))
      ∙ agree eta (fst v ∘ square 4) (power 2 ∘ fst v) (compare line v)
      ∙ cong (pos 8 ℤ[ G ]·_) (scale 4 2 (fst v)))

  five : EtaOnto → OnLine → OnSphere → (v : Result) →
    pos 5 ℤ[ G ]· (pos 48 ℤ[ G ]· obs 4 (fst v)) ≡ 1π' 10
  five eta line degree v = sym (multiply G (obs 4 (fst v)) 5 48) ∙ period eta line degree v
