{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CompositeTableEdges where

-- Compose complete table observers through the literal native graph
-- functor.  The endpoint equation is obtained from the original full
-- observer square and the full graph-functor composition homotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; Square→compPath)
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Physical.ChamberEdgeTables as B

module Chain {ℓ : Level} (Small Middle Large : R.Diagram ℓ) where
  module Before = B.Tables Middle Large using (Table; View; Full; observer; module View)
  module After = B.Tables Small Large using (Table; View; Full; observer; winding; module View)

  table : Before.Table → F.Morphism Small Middle → After.Table
  table b c = F.compose c b

  read : (b : Before.Table) (v : Before.View b) (x : R.Realization Middle)
    → Before.observer (b , v) x ≡ F.realize b x
  read b v (G.vertex x) = Before.View.node v x
  read b v (G.edge e i) j = compPath→Square (Before.View.edge v e) i j

  chart : (b : Before.Table) → Before.View b
    → (c : F.Morphism Small Middle) → After.View (table b c)
  chart b v c = record
    { map = Before.observer (b , v) ∘ F.realize c
    ; node = λ x → Before.View.node v (F.vertices c x)
    ; edge = boundary
    }
    where
    map-path : (e : R.Edges Small)
      → After.winding (table b c) e
        ≡ cong (F.realize b ∘ F.realize c) (G.edge e)
    map-path e j i = F.realize-compose c b (G.edge e i) j
    boundary : (e : R.Edges Small)
      → cong (Before.observer (b , v) ∘ F.realize c) (G.edge e)
          ∙ Before.View.node v (F.vertices c (R.target Small e))
        ≡ Before.View.node v (F.vertices c (R.source Small e))
          ∙ After.winding (table b c) e
    boundary e = Square→compPath
        (λ i j → read b v (F.realize c (G.edge e i)) j)
      ∙ cong (Before.View.node v (F.vertices c (R.source Small e)) ∙_) (sym (map-path e))

  full : Before.Full → F.Morphism Small Middle → After.Full
  full b c = table (b .fst) c , chart (b .fst) (b .snd) c

  observer-readback : (b : Before.Full) (c : F.Morphism Small Middle)
    (x : R.Realization Small)
    → After.observer (full b c) x ≡ Before.observer b (F.realize c x)
  observer-readback b c x = refl
