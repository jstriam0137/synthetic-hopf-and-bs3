{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveEight where

open import Cubical.Foundations.Prelude

private
  module ProjectiveConjugateBasis where
    -- Evaluate bundle conjugation on the projective line, retaining an
    -- actual homotopy after passage to the loop-suspension unit.
    open import Cubical.Foundations.GroupoidLaws using (doubleCompPath-elim; rUnit; rCancel)
    open import Cubical.Foundations.Pointed
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; toSusp)
    open import Cubical.HITs.Sn using (S₊∙; ptSn)
    open import TorusSmallRestriction using (BT)
    open import StemSeven.ProjectiveExtension using (module CP; circle; basis; power; L)
    open import StemSeven.ProjectiveConjugate using (α; line-natural; conjugate)
    open import StemSeven.CircleConjugate using (scale)
    open import Cubical.Foundations.Path using (sym≡cong-sym)

    private
      A = typ (Ω BT)
      g : Susp A → L
      g x = toSusp (S₊∙ 2) (suspFun (fst circle) x)

      c : g north ≡ refl
      c = rCancel (merid (ptSn 2))
      p : (a : A) → g north ≡ g south
      p a = cong g (merid a)
      d : g south ≡ refl
      d = sym (sym c ∙ p refl)

      action : A → Path L refl refl
      action a = sym c ∙∙ p a ∙∙ d
      base : action refl ≡ refl
      base = doubleCompPath-elim (sym c) (p refl) d ∙ rCancel (sym c ∙ p refl)

      normal : Susp A → L
      normal north = refl
      normal south = refl
      normal (merid a i) = action a i

      compare : (x : Susp A) → g x ≡ normal x
      compare north = c
      compare south = d
      compare (merid a i) j = doubleCompPath-filler (sym c) (p a) d j i

      step : (x : Susp A) → normal (suspFun α x) ≡ sym (normal x)
      step north = refl
      step south = refl
      step (merid a i) j = (scale action base a ∙ sym≡cong-sym (action a)) j i

      law : (x : Susp A) → g (suspFun α x) ≡ sym (g x)
      law x = compare (suspFun α x) ∙ step x ∙ cong sym (sym (compare x))

    abstract
      negative : (x : CP.HP 1) → basis (conjugate 1 x) ≡ sym (basis x)
      negative x = cong g (line-natural x) ∙ law (fst CP.line-suspension x)

-- Conjugation acts by -1 on the line and by +1 on the fourfold
-- join. Thus the sum of f and its conjugate is trivial on the
-- line but has obstruction 2 times that of f.
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; lUnit; rUnit; symDistr)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.ProjectiveExtension using (module CP; L; obs; power; basis; extend')
open import StemSeven.ProjectiveThree using (Section; build)
import StemSeven.ProjectiveThree as Third
open import StemSeven.ProjectiveDifference using (fourth)
open import StemSeven.ProjectiveConjugate using (conjugate)
open ProjectiveConjugateBasis using (negative)
open import StemSeven.ProjectiveAddition using (scale; add; zero)
open import StemSeven.ProjectiveFour using (G; bottom)

OnSphere : Type₀
OnSphere = (f : CP.HP 3 → L) → obs 3 (f ∘ conjugate 3) ≡ obs 3 f

Result8 : Type₀
Result8 = Σ[ g ∈ (CP.HP 4 → L) ] ((z : CP.HP 1) → g (bottom z) ≡ power 8 (power 24 (basis z)))

private
  module H = GroupStr (snd G)

  slide : (n : ℕ) (x : L) → power n x ∙ x ≡ x ∙ power n x
  slide 0 x = sym (lUnit x) ∙ rUnit x
  slide (suc n) x = sym (assoc x (power n x) x) ∙ cong (x ∙_) (slide n x)

  invert : (n : ℕ) (x : L) → power n (sym x) ≡ sym (power n x)
  invert 0 x = refl
  invert (suc n) x = cong (sym x ∙_) (invert n x)
    ∙ sym (symDistr (power n x) x) ∙ cong sym (slide n x)

  compare : (n : ℕ) → (v : Section n) → (z : CP.HP 1) →
    fst v (conjugate 3 (Third.bottom z)) ∙ fst v (Third.bottom z) ≡ refl
  compare n (f , e) z = cong₂ _∙_ (e (conjugate 1 z)
    ∙ cong (power n) (negative z) ∙ invert n (basis z)) (e z)
    ∙ lCancel (power n (basis z))

abstract
  kills : EtaOnto → OnSphere → (n : ℕ) → (v : Section n) →
    pos 8 ℤ[ G ]· obs 3 (fst v) ≡ 1π' 8
  kills eta degree n v = multiply G x 4 2 ∙ cong (pos 4 ℤ[ G ]·_)
    (cong₂ H._·_ (sym (degree f)) (H.·IdR x) ∙ sym (add 3 (f ∘ conjugate 3) f))
    ∙ sym (scale 3 4 d) ∙ T.rec (H.is-set _ _)
      (λ path → cong (obs 3) (funExt path) ∙ zero 3) (fourth eta d (compare n v))
    where
    f : CP.HP 3 → L
    f = fst v
    x : fst G
    x = obs 3 f
    d : CP.HP 3 → L
    d z = f (conjugate 3 z) ∙ f z

  construct : EtaOnto → OnSphere → T.∥ Result8 ∥₁
  construct eta degree = T.rec T.squash₁ extend build
    where
    extend : Section 24 → T.∥ Result8 ∥₁
    extend v = T.map (λ { (g , p) → g , λ x →
      p (Third.bottom x) ∙ cong (power 8) (snd v x) })
      (extend' 3 8 (fst v) (kills eta degree 24 v))
