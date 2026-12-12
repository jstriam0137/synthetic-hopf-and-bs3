{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixKernel where

-- Six suspensions from π₁₀ S³ to π₁₆ S⁹. The first suspension is
-- an isomorphism once the fourth stem vanishes. The next three
-- contribute at most factors 2 and 4 to the kernel. The last two
-- together are injective.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Projection using (D₇; G; Projection; SphereFibre)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.FromThree using (S)
open import StemSeven.OddKernel using (Source)
import StemSeven.OddKernel as K
import StemSeven.JamesCoordinates as C
import StemSeven.JamesBound as B
import StemSeven.JamesDescent as D
import StemSeven.JamesResidual as R
import StemSeven.Parity as P
import StemSeven.TripleBottom as T

first : GroupHom S (π'Gr 10 (S₊∙ 4))
first = suspMapπ'Hom {A = S₊∙ 3} 9

two : GroupHom S Source
two = compGroupHom first B.Four.suspension

four : GroupHom S D₇
four = compGroupHom two D.double

E : GroupHom S G
E = compGroupHom four P.double

Residual : ℕ → Type₀
Residual n = (u : fst Source) → pos n ℤ[ R.C.Q ]· fst R.residual u ≡ GroupStr.1g (snd R.C.Q)

private
  open IsGroupHom

  module Combine {A B C : Group₀} (u : GroupHom A B) (v : GroupHom B C)
    (m n : ℕ)
    (before : (b : fst B) → isInIm u (pos m ℤ[ B ]· b))
    (after : (c : fst C) → isInIm v (pos n ℤ[ C ]· c)) where
    together : (c : fst C) → isInIm (compGroupHom u v) (pos (m · n) ℤ[ C ]· c)
    together c = PT.rec PT.squash₁ (λ { (b , p) → PT.map (λ { (a , q) →
      a , cong (fst v) q ∙ homPresℤ· v b (pos m)
        ∙ cong (pos m ℤ[ C ]·_) p ∙ sym (multiply C c m n) }) (before b) }) (after c)

module Lower (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7))) where
  private
    module L = C.On q s 9

    boundary-injective : isInjective L.∂
    boundary-injective a p = PT.rec (GroupStr.is-set (snd L.A) _ _)
      (λ { (x , r) → sym r ∙ cong (fst (L.Q.A→B 10)) (isContr→isProp e x (1π' 11))
        ∙ pres1 (snd (L.Q.A→B 10)) }) (L.Q.Ker-B→fib⊂Im-A→B 9 a p)

    bij : BijectionIso S L.A
    BijectionIso.fun bij = first
    BijectionIso.inj bij x p = L.injective x (cong (fst L.∂) p ∙ pres1 (snd L.∂))
    BijectionIso.surj bij a = PT.∣ fst (L.representative a) ,
      isInjective→isMono L.∂ boundary-injective (snd (L.representative a)) ∣₁

  first-onto : isSurjective first
  first-onto = BijectionIso.surj bij

  first-injective : isInjective first
  first-injective = BijectionIso.inj bij

  first-equivalence : GroupEquiv S (π'Gr 10 (S₊∙ 4))
  first-equivalence = BijectionIsoToGroupEquiv bij

  abstract
    kernel : (x : fst S) → isInKer four x → pos 8 ℤ[ S ]· x ≡ 1π' 10
    kernel x p = multiply S x 2 4 ∙ T.On.kernel q s e (pos 4 ℤ[ S ]· x)
      (homPresℤ· two x (pos 4) ∙ K.kernel (fst two x) p)

    descent : (n : ℕ) → Residual n → (u : fst Source) →
      isInIm four (pos n ℤ[ D₇ ]· fst D.double u)
    descent n small u = PT.rec PT.squash₁
      (λ { (a , p) → PT.map (λ { (x , r) → x , cong (fst R.triple) r ∙ p })
        (BijectionIso.surj bij a) })
      (R.C.kernel _ (homPresℤ· R.C.project (fst D.double u) (pos n) ∙ small u))

    multiples : (n : ℕ) → Residual n → (d : fst D₇) →
      isInIm four (pos (n · 4) ℤ[ D₇ ]· d)
    multiples n small d = PT.rec PT.squash₁ (λ { (u , p) → PT.map (λ { (x , r) →
      x , r ∙ cong (pos n ℤ[ D₇ ]·_) p ∙ sym (multiply D₇ d n 4) })
      (descent n small u) }) (D.descend d)

module On (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7)))
  (h : Projection) (t : SphereFibre h) where
  private
    module L = Lower q s e
    module V = P.On h t
  abstract
    kernel : (x : fst S) → isInKer E x → pos 8 ℤ[ S ]· x ≡ 1π' 10
    kernel x p = L.kernel x (V.mono (fst four x) p)

    multiples : (n : ℕ) → Residual n → (g : fst G) →
      isInIm E (pos ((n · 4) · 2) ℤ[ G ]· g)
    multiples n small = Combine.together four P.double (n · 4) 2 (L.multiples n small) V.doubles

    descend : Residual 6 → (g : fst G) → isInIm E (pos 48 ℤ[ G ]· g)
    descend = multiples 6

    descend-two : Residual 2 → (g : fst G) → isInIm E (pos 16 ℤ[ G ]· g)
    descend-two = multiples 2
