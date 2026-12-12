{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TorusCross where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Int.Base using (abs)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Join using (join; join→; push; joinAssocDirect; Iso→joinIso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import StemSeven.ProjectiveExtension using (module CP)
open import DiagonalTorus public using (T; o; Line)
open import DiagonalDegree public using (degree; degree-law)
import DiagonalDegree as Degree
import TorusSmallRestriction as S
import TorusTwoLines as Lines

module On {ℓ : Level} (B : Pointed ℓ) (i : T → typ B)
  (restriction : (x : T) → S.bundle x ≃ (i x ≡ pt B))
  (loops : Ω B ≃∙ S₊∙ 3) where
  open Lines.Pull B i restriction public using (t; left; right; sphere; base)

  HS HT : T → Type ℓ
  HS x = join (S₊ 3) (t x ≡ t x)
  HT x = join (t x ≡ pt B) (pt B ≡ t x)

  four : (x : T) → CP.coordinates 3 x ≃ HT x
  four x = compEquiv joinAssocDirect
    (isoToEquiv (Iso→joinIso (equivToIso (left x)) (equivToIso (right x))))

  -- CP³ carries a section. Its boundary is the full fibre over CP⁴.
  over-three : (u : CP.HP 3) → HT (fst u)
  over-three (x , z) = four x .fst z

  chart : Ω (typ B , t o) ≃∙ S₊∙ 3
  chart = subst (λ y → Ω (typ B , y) ≃∙ S₊∙ 3) (sym base) loops

  private module D = Degree.AtDegree t sphere chart
  open D public using () renaming (right to wire)
  open D public using (diagonal; boundary; on-origin)

  -- The incoming marked sphere includes a constant three-sphere and a
  -- three-sphere testing the family via the Whitehead square.
  source : (x : T) → join (S₊ 3) (join (S₊ 1) (Line x)) → HS x
  source x = join→ (λ c → c) (diagonal x)

  private
    mark : D.test (ptSn 3) ≡ refl
    mark = cong (diagonal o) (push (ptSn 1) refl)

  component : S₊∙ 3 →∙ S₊∙ 3
  component = D.marked mark

  absolute-degree : abs (degree .fst .fst ST.∣ component ∣₂) ≡ 2
  absolute-degree = D.two mark
