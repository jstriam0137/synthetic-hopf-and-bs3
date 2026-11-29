{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.BasedPathGauge where

-- A complete point-and-cap space is contractible.  The comparison below
-- takes place in that whole space, with the point allowed to move; it
-- asserts no uniqueness in a fixed target path or square fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import SyntheticGeometry.BS3.Selected.PointSaturation

module Construction {ℓ : Level} {A : Type ℓ} (base : A) where
  Based : Type ℓ
  Based = Σ[ x ∈ A ] (x ≡ base)

  centre : Based
  centre = base , refl

  canonical : (d : Based) → d ≡ centre
  canonical d t = snd d t , λ j → snd d (t ∨ j)

  contractible : isContr Based
  contractible = centre , λ d → sym (canonical d)

  gauge : {d : Based} (p : d ≡ centre) → cong fst p ≡ snd d
  gauge p = rUnit (cong fst p)
    ∙ Square→compPath (λ t j → snd (p t) j)
    ∙ sym (rUnit (snd (p i0)))

  comparison : {d : Based} (p : d ≡ centre) → p ≡ canonical d
  comparison p = rUnit p
    ∙ Square→compPath (λ t j → canonical (p t) j)
    ∙ sym (rUnit (canonical (p i0)))

  private
    project-left project-right : I → I → I → A
    project-left r i j = saturatePointValue base base base r
      (cong (cong fst) (comparison (refl {x = centre})) i j)
    project-right r i j = saturatePointValue base base base r
      (gauge (refl {x = centre}) i j)

    project-unit : cong (cong fst) (comparison (refl {x = centre}))
      ≡ gauge (refl {x = centre})
    project-unit h i j = hcomp (λ r → λ
      { (h = i0) → project-left r i j
      ; (h = i1) → project-right r i j
      ; (i = i0) → project-left r i0 j
      ; (i = i1) → project-left r i1 j
      ; (j = i0) → base
      ; (j = i1) → base
      }) base

  project : {d : Based} (p : d ≡ centre)
    → cong (cong fst) (comparison p) ≡ gauge p
  project p = J
    (λ d q → cong (cong fst) (comparison (sym q)) ≡ gauge (sym q))
    project-unit (sym p)

  unique : {d : Based} (p : d ≡ centre) (q : p ≡ canonical d)
    → gauge p ≡ cong (cong fst) q
  unique {d = d} p q = sym (project p)
    ∙ cong (λ r → cong (cong fst) r)
      (isContr→isProp
        (isContr→isContrPath
          (isContr→isContrPath contractible d centre) p (canonical d))
        (comparison p) q)
