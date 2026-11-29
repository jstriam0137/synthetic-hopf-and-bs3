{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Cellular.ConeCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.S1.Base as Circle
import Cubical.HITs.Pushout.Base as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P

private
  variable
    ℓ ℓ' : Level

module _ {Y : Type ℓ} (h : Circle.S¹ → Y) (y : Y) where
  circle-sections-Iso :
    Iso ((z : Circle.S¹) → h z ≡ y)
      (Σ[ p ∈ h Circle.base ≡ y ] Square p p (cong h Circle.loop) refl)
  circle-sections-Iso .Iso.fun s = s Circle.base , (λ i → s (Circle.loop i))
  circle-sections-Iso .Iso.inv (p , s) Circle.base = p
  circle-sections-Iso .Iso.inv (p , s) (Circle.loop i) = s i
  circle-sections-Iso .Iso.sec z = refl
  circle-sections-Iso .Iso.ret s = funExt λ
    { Circle.base → refl ; (Circle.loop i) → refl }

module _ {Y : Type ℓ} (h : Circle.S¹ → Y) where
  NullCone : Type ℓ
  NullCone = Σ[ y ∈ Y ] ((z : Circle.S¹) → h z ≡ y)

  cone-null-equiv : NullCone ≃ (cong h Circle.loop ≡ refl)
  cone-null-equiv = compEquiv
    (Σ-cong-equiv-snd (λ y → isoToEquiv (circle-sections-Iso h y)))
    (compEquiv (invEquiv Σ-assoc-≃)
      (compEquiv (Σ-contractFst (isContrSingl (h Circle.base)))
        (flipSquareEquiv {a₀₋ = refl} {a₁₋ = refl} {a₋₀ = cong h Circle.loop} {a₋₁ = refl})))

module _ {Y : Type ℓ} {a b c : Y} (p : a ≡ b) (q : b ≡ c) (r : a ≡ c) where
  triangle-word : a ≡ a
  triangle-word = p ∙ refl ∙ q ∙ refl ∙ sym r ∙ refl

  triangle-word-normalizes : triangle-word ≡ (p ∙ q) ∙ sym r
  triangle-word-normalizes =
    cong (λ s → p ∙ refl ∙ q ∙ refl ∙ s) (sym (rUnit (sym r)))
    ∙ cong (λ s → p ∙ refl ∙ q ∙ s) (sym (lUnit (sym r)))
    ∙ cong (p ∙_) (sym (lUnit (q ∙ sym r)))
    ∙ assoc p q (sym r)

  abstract
    triangle-square-equiv : Square p r refl q ≃ (triangle-word ≡ refl)
    triangle-square-equiv = compEquiv (Square≃doubleComp p r refl q)
      (compEquiv
        (compPathlEquiv (sym (doubleCompPath-elim refl p q
          ∙ cong (_∙ q) (sym (lUnit p)))))
        (compEquiv (congEquiv (compPathrEquiv (sym r)))
          (compEquiv (compPathrEquiv (rCancel r))
            (compPathlEquiv triangle-word-normalizes))))

module MappingOut (P : P.Presentation ℓ) (Y : Type ℓ') where
  open P.Presentation P

  GraphData : Type (ℓ-max ℓ ℓ')
  GraphData = Σ[ v ∈ (Vertex → Y) ] ((e : Edge) → v (source e) ≡ v (target e))

  graph-decode : GraphData → P.Graph P → Y
  graph-decode (v , e) (P.point x) = v x
  graph-decode (v , e) (P.edge x i) = e x i

  graph-encode : (P.Graph P → Y) → GraphData
  graph-encode h = (h ∘ P.point) , (λ e → cong h (P.edge e))

  graph-data-Iso : Iso (P.Graph P → Y) GraphData
  graph-data-Iso = iso graph-encode graph-decode (λ d → refl)
    (λ h → funExt λ { (P.point x) → refl ; (P.edge e i) → refl })

  Cocone : Type (ℓ-max ℓ ℓ')
  Cocone = Σ[ h ∈ (P.Graph P → Y) ]
    Σ[ k ∈ (Triangle → Y) ] ((a : Triangle × Circle.S¹) → h (P.boundary-map P a) ≡ k (fst a))

  cocone-decode : Cocone → P.Realization P → Y
  cocone-decode (h , k , p) (Pushout.inl x) = h x
  cocone-decode (h , k , p) (Pushout.inr t) = k t
  cocone-decode (h , k , p) (Pushout.push a i) = p a i

  cocone-encode : (P.Realization P → Y) → Cocone
  cocone-encode h = h ∘ Pushout.inl , h ∘ Pushout.inr , (λ a → cong h (Pushout.push a))

  cocone-Iso : Iso (P.Realization P → Y) Cocone
  cocone-Iso = iso cocone-encode cocone-decode (λ c → refl)
    (λ h → funExt λ
      { (Pushout.inl x) → refl ; (Pushout.inr t) → refl ; (Pushout.push a i) → refl })

  regroup-cones : (h : P.Graph P → Y)
    → Iso (Σ[ k ∈ (Triangle → Y) ] ((a : Triangle × Circle.S¹) → h (P.boundary-map P a) ≡ k (fst a)))
      ((t : Triangle) → NullCone (λ z → h (P.boundary-map P (t , z))))
  regroup-cones h .Iso.fun (k , p) t = k t , (λ z → p (t , z))
  regroup-cones h .Iso.inv c = (λ t → fst (c t)) , (λ { (t , z) → snd (c t) z })
  regroup-cones h .Iso.sec c = refl
  regroup-cones h .Iso.ret c = refl

  GraphCharts : Type (ℓ-max ℓ ℓ')
  GraphCharts = Σ[ h ∈ (P.Graph P → Y) ] ((t : Triangle) → cong h (P.boundary-word P t) ≡ refl)

  graph-charts-equiv : (P.Realization P → Y) ≃ GraphCharts
  graph-charts-equiv = compEquiv (isoToEquiv cocone-Iso)
    (Σ-cong-equiv-snd (λ h → compEquiv (isoToEquiv (regroup-cones h))
      (equivΠCod (λ t → cone-null-equiv (λ z → h (P.boundary-map P (t , z)))))))

  Word : (d : GraphData) (t : Triangle)
    → fst d (source (first t)) ≡ fst d (source (first t))
  Word (v , e) t = e (first t)
    ∙ cong v (endpoint₁₂ t)
    ∙ e (last t)
    ∙ cong v (endpoint₂₃ t)
    ∙ sym (e (long t))
    ∙ sym (cong v (endpoint₀₁ t))

  Cells : Type (ℓ-max ℓ ℓ')
  Cells = Σ[ d ∈ GraphData ] ((t : Triangle) → Word d t ≡ refl)

  map-word : (h : P.Graph P → Y) (t : Triangle)
    → cong h (P.boundary-word P t) ≡ Word (graph-encode h) t
  map-word h t =
    cong-∙ h (P.edge (first t))
      (cong P.point (endpoint₁₂ t) ∙ P.edge (last t) ∙ cong P.point (endpoint₂₃ t)
        ∙ sym (P.edge (long t)) ∙ sym (cong P.point (endpoint₀₁ t)))
    ∙ cong (cong h (P.edge (first t)) ∙_)
      (cong-∙ h (cong P.point (endpoint₁₂ t))
        (P.edge (last t) ∙ cong P.point (endpoint₂₃ t)
          ∙ sym (P.edge (long t)) ∙ sym (cong P.point (endpoint₀₁ t)))
      ∙ cong (cong (h ∘ P.point) (endpoint₁₂ t) ∙_)
        (cong-∙ h (P.edge (last t))
          (cong P.point (endpoint₂₃ t) ∙ sym (P.edge (long t)) ∙ sym (cong P.point (endpoint₀₁ t)))
        ∙ cong (cong h (P.edge (last t)) ∙_)
          (cong-∙ h (cong P.point (endpoint₂₃ t))
            (sym (P.edge (long t)) ∙ sym (cong P.point (endpoint₀₁ t)))
          ∙ cong (cong (h ∘ P.point) (endpoint₂₃ t) ∙_)
            (cong-∙ h (sym (P.edge (long t)))
              (sym (cong P.point (endpoint₀₁ t)))))))


  rec-word : (d : GraphData) (t : Triangle)
    → cong (graph-decode d) (P.boundary-word P t) ≡ Word d t
  rec-word d t = map-word (graph-decode d) t

  cells-equiv : (P.Realization P → Y) ≃ Cells
  cells-equiv = compEquiv graph-charts-equiv
    (compEquiv
      (invEquiv (Σ-cong-equiv-fst (invEquiv (isoToEquiv graph-data-Iso))))
      (Σ-cong-equiv-snd (λ d → equivΠCod (λ t → compPathlEquiv (sym (rec-word d t))))))
