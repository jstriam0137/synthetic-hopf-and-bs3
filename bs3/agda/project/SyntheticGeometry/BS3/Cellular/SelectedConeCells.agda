{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Cellular.SelectedConeCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
import Cubical.HITs.S1.Base as Circle
import Cubical.HITs.Pushout.Base as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P
open import SyntheticGeometry.BS3.Cellular.ConeCells

-- A selected family of complete cone cells on the same underlying graph.
-- Keeping the graph fixed makes deleting and reattaching chambers an
-- ordinary pushout decomposition, including all boundary maps.
module Selected {ℓ ℓT : Level} (P : P.Presentation ℓ) (T : Type ℓT)
  (label : T → P.Presentation.Triangle P) where

  boundary-map : T × Circle.S¹ → P.Graph P
  boundary-map (t , z) = P.boundary-map P (label t , z)

  Realization : Type (ℓ-max ℓ ℓT)
  Realization = Pushout.Pushout boundary-map fst

  module Maps {ℓY : Level} (Y : Type ℓY) where
    module M = MappingOut P Y

    Cocone : Type (ℓ-max ℓ (ℓ-max ℓT ℓY))
    Cocone = Σ[ h ∈ (P.Graph P → Y) ] Σ[ k ∈ (T → Y) ]
      ((a : T × Circle.S¹) → h (boundary-map a) ≡ k (fst a))

    cocone-decode : Cocone → Realization → Y
    cocone-decode (h , k , p) (Pushout.inl x) = h x
    cocone-decode (h , k , p) (Pushout.inr t) = k t
    cocone-decode (h , k , p) (Pushout.push a i) = p a i

    cocone-encode : (Realization → Y) → Cocone
    cocone-encode h = h ∘ Pushout.inl , h ∘ Pushout.inr , λ a → cong h (Pushout.push a)

    cocone-Iso : Iso (Realization → Y) Cocone
    cocone-Iso = iso cocone-encode cocone-decode (λ _ → refl)
      (λ h → funExt λ
        { (Pushout.inl x) → refl ; (Pushout.inr t) → refl ; (Pushout.push a i) → refl })

    regroup : (h : P.Graph P → Y)
      → Iso (Σ[ k ∈ (T → Y) ] ((a : T × Circle.S¹) → h (boundary-map a) ≡ k (fst a)))
        ((t : T) → NullCone (λ z → h (boundary-map (t , z))))
    regroup h .Iso.fun (k , p) t = k t , λ z → p (t , z)
    regroup h .Iso.inv c = (λ t → fst (c t)) , λ { (t , z) → snd (c t) z }
    regroup h .Iso.sec _ = refl
    regroup h .Iso.ret _ = refl

    GraphCharts : Type (ℓ-max ℓ (ℓ-max ℓT ℓY))
    GraphCharts = Σ[ h ∈ (P.Graph P → Y) ]
      ((t : T) → cong h (P.boundary-word P (label t)) ≡ refl)

    graph-charts-equiv : (Realization → Y) ≃ GraphCharts
    graph-charts-equiv = compEquiv (isoToEquiv cocone-Iso)
      (Σ-cong-equiv-snd λ h → compEquiv (isoToEquiv (regroup h))
        (equivΠCod λ t → cone-null-equiv (λ z → h (boundary-map (t , z)))))

    Cells : Type (ℓ-max ℓ (ℓ-max ℓT ℓY))
    Cells = Σ[ d ∈ M.GraphData ] ((t : T) → M.Word d (label t) ≡ refl)

    cells-equiv : (Realization → Y) ≃ Cells
    cells-equiv = compEquiv graph-charts-equiv
      (compEquiv
        (invEquiv (Σ-cong-equiv-fst (invEquiv (isoToEquiv M.graph-data-Iso))))
        (Σ-cong-equiv-snd λ d → equivΠCod λ t → compPathlEquiv (sym (M.rec-word d (label t)))))

    vertex-beta : (h : Realization → Y) (v : P.Presentation.Vertex P)
      → fst (fst (fst cells-equiv h)) v ≡ h (Pushout.inl (P.point v))
    vertex-beta h v = refl
