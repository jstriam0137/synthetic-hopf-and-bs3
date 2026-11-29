{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ConeReader where

-- The complete marked reading of a contractible cone is a fiber of its
-- suspension observation equivalence.  The entire meridian family, its
-- pole markings, and both panel caps are retained by postcomposition.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval; mirror; interval-contr)

private variable ℓX ℓY ℓZ : Level

private
  disk-space-contr : isContr (S.Susp Interval)
  disk-space-contr = isOfHLevelRespectEquiv 0
    (S.congSuspEquiv (isContr→Equiv (tt , λ { tt → refl }) interval-contr)) interval-contr

Observation : (Y : Type ℓY) → Type ℓY
Observation Y = Σ Y (λ n → Σ Y (λ s → Interval → n ≡ s))

Panels : {Y : Type ℓY} → Observation Y → Type ℓY
Panels z = R.Sections.Data
  (λ i → R.Oriented (z .snd .snd S.north) (z .snd .snd S.south)
    (z .snd .snd i) (z .snd .snd (mirror i))) S.north S.south
  (R.vertical (z .snd .snd S.north) (z .snd .snd S.south))
  (R.horizontal (z .snd .snd S.north) (z .snd .snd S.south))

post : {Y : Type ℓY} {Z : Type ℓZ} → (Y → Z) → Observation Y → Observation Z
post g (n , s , r) = g n , g s , (λ i → cong g (r i))

map-panel : {Y : Type ℓY} {Z : Type ℓZ} (g : Y → Z) {z : Observation Y}
  → Panels z → Panels (post g z)
map-panel g u .fst i = R.map-square g (u .fst i)
map-panel g {z} u .snd .fst = cong (R.map-square g) (u .snd .fst)
  ∙ R.Mapping.vertical-cap g (z .snd .snd S.north) (z .snd .snd S.south)
map-panel g {z} u .snd .snd = cong (R.map-square g) (u .snd .snd)
  ∙ R.Mapping.horizontal-cap g (z .snd .snd S.north) (z .snd .snd S.south)

private
  compose-cap : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
    (f : X → Y) (g : Y → Z) {x x′ : X} {y : Y} {z : Z}
    (p : x ≡ x′) (e : f x′ ≡ y) (e′ : g y ≡ z) (e″ : g (f x′) ≡ z)
    → cong g e ∙ e′ ≡ e″
    → cong g (cong f p ∙ e) ∙ e′ ≡ cong (g ∘ f) p ∙ e″
  compose-cap f g p e e′ e″ h = cong (_∙ e′) (cong-∙ g (cong f p) e)
    ∙ sym (assoc (cong (g ∘ f) p) (cong g e) e′)
    ∙ cong (cong (g ∘ f) p ∙_) h

map-compose : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {z : Observation X} (u : Panels z)
  → map-panel g (map-panel f u) ≡ map-panel (g ∘ f) u
map-compose f g {z} u h .fst i = R.map-square (g ∘ f) (u .fst i)
map-compose f g {z} u h .snd .fst = compose-cap (R.map-square f) (R.map-square g)
  (u .snd .fst) (R.Mapping.vertical-cap f p q)
  (R.Mapping.vertical-cap g (cong f p) (cong f q))
  (R.Mapping.vertical-cap (g ∘ f) p q) (R.Composition.vertical-compose f g p q) h
  where p = z .snd .snd S.north; q = z .snd .snd S.south
map-compose f g {z} u h .snd .snd = compose-cap (R.map-square f) (R.map-square g)
  (u .snd .snd) (R.Mapping.horizontal-cap f p q)
  (R.Mapping.horizontal-cap g (cong f p) (cong f q))
  (R.Mapping.horizontal-cap (g ∘ f) p q) (R.Composition.horizontal-compose f g p q) h
  where p = z .snd .snd S.north; q = z .snd .snd S.south

map-subst : {Y : Type ℓY} {Z : Type ℓZ} (g : Y → Z)
  {z z′ : Observation Y} (p : z ≡ z′) (u : Panels z)
  → map-panel g (subst Panels p u) ≡ subst Panels (cong (post g) p) (map-panel g u)
map-subst g {z} p u = J
  (λ z′ p → map-panel g (subst Panels p u)
    ≡ subst Panels (cong (post g) p) (map-panel g u))
  (cong (map-panel g) (transportRefl u) ∙ sym (transportRefl (map-panel g u))) p

observation-iso : {Y : Type ℓY} → Iso (S.Susp Interval → Y) (Observation Y)
observation-iso .Iso.fun f = f S.north , f S.south , (λ i → cong f (S.merid i))
observation-iso .Iso.inv (n , s , r) S.north = n
observation-iso .Iso.inv (n , s , r) S.south = s
observation-iso .Iso.inv (n , s , r) (S.merid i j) = r i j
observation-iso .Iso.sec z = refl
observation-iso .Iso.ret f = funExt λ { S.north → refl; S.south → refl; (S.merid i j) → refl }

module Reader {X : Type ℓX} (x-contr : isContr X) {n s : X} (r : Interval → n ≡ s) where
  source : Observation X
  source = n , s , r
  sigma : S.Susp Interval → X
  sigma = observation-iso .Iso.inv source

  observation : {Y : Type ℓY} → (X → Y) → Observation Y
  observation f = post f source

  observation-equiv : {Y : Type ℓY} → (X → Y) ≃ Observation Y
  observation-equiv = compEquiv
    (preCompEquiv (sigma , isEquivFromIsContr sigma disk-space-contr x-contr))
    (isoToEquiv observation-iso)

  Charts : {Y : Type ℓY} → Observation Y → Type (ℓ-max ℓX ℓY)
  Charts z = fiber observation z

  chart-contr : {Y : Type ℓY} (z : Observation Y) → isContr (Charts z)
  chart-contr z = observation-equiv .snd .equiv-proof z

  chosen : {Y : Type ℓY} (z : Observation Y) → Charts z
  chosen z = chart-contr z .fst

  unique : {Y : Type ℓY} (z : Observation Y) (a b : Charts z) → a ≡ b
  unique z = isContr→isProp (chart-contr z)

  make : {Y : Type ℓY} {z : Observation Y} (f : X → Y)
    (en : f n ≡ z .fst) (es : f s ≡ z .snd .fst)
    → ((i : Interval) → cong f (r i) ∙ es ≡ en ∙ z .snd .snd i) → Charts z
  make f en es edges = f , λ h → en h , es h ,
    (λ i → compPath→Square (sym (edges i)) h)

  action : {Y : Type ℓY} {z : Observation Y} → Charts z → Panels source → Panels z
  action (f , e) u = subst Panels e (map-panel f u)

  same : {Y : Type ℓY} {z : Observation Y} (a b : Charts z) (u : Panels source)
    → action a u ≡ action b u
  same {z = z} a b u = cong (λ c → action c u) (unique z a b)

  post-chart : {Y : Type ℓY} {Z : Type ℓZ} (g : Y → Z) {z : Observation Y}
    → Charts z → Charts (post g z)
  post-chart g (f , e) = (g ∘ f) , cong (post g) e

  post-action : {Y : Type ℓY} {Z : Type ℓZ} (g : Y → Z) {z : Observation Y}
    (a : Charts z) (u : Panels source)
    → map-panel g (action a u) ≡ action (post-chart g a) u
  post-action g (f , e) u = map-subst g e (map-panel f u)
    ∙ cong (subst Panels (cong (post g) e)) (map-compose f g u)
