{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Boundary.Evaluation.CornerData where

open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Foundations.NormalizedCellOperators as Op
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Boundary.Evaluation.CanonicalPoint as Point

module Shape {ℓx ℓb : Level} {X : Type ℓx} {B : Type ℓb} (ρ : X → B) where
  module G = Point.Shape ρ
  record Datum : Type (ℓ-max ℓx ℓb) where
    constructor datum
    field
      trace : I → I → B
      cells : (i : I) → G.Cell (trace (~ i) i1)

  expand : Datum → G.Packet
  G.Packet.a (expand (datum h c)) = h i0 i0
  G.Packet.b (expand (datum h c)) = h i1 i0
  G.Packet.c (expand (datum h c)) = h i1 i1
  G.Packet.d (expand (datum h c)) = h i0 i1
  G.Packet.first (expand (datum h c)) k = h k i0
  G.Packet.local (expand (datum h c)) i = h i1 i
  G.Packet.lower (expand (datum h c)) i = h i0 i
  G.Packet.upper (expand (datum h c)) i = h (~ i) i1
  G.Packet.homotopy (expand (datum h c)) k i = h k i
  G.Packet.op (expand (datum h c)) = c i0
  G.Packet.last (expand (datum h c)) = c i1
  G.Packet.ops (expand (datum h c)) i = c i
  evaluate : I → Datum → G.Observation
  evaluate i v = G.evaluate i (expand v)

module Evaluation {ℓx ℓb ℓs : Level} {X : Type ℓx} {B : Type ℓb} {S : Type ℓs}
  (unit : X → S) (ρ : X → B) where
  module G = Shape ρ
  module E = Point.Evaluation unit ρ
  module At {a b c d : E.Map} (first : a ≡ b) (local : b ≡ c) (lower : a ≡ d) (upper : c ≡ d)
    (homotopy : PathP (λ k → first k ≡ upper (~ k)) lower local)
    {op : Op.Operators unit ρ c} {last : Op.Operators unit ρ d}
    (ops : PathP (λ i → Op.Operators unit ρ (upper i)) op last) where
    module A = E.At first local lower upper homotopy ops
    sample : S → G.Datum
    sample s = G.datum (λ k i → fst (homotopy k i) s) (λ i → fst (ops i) s)
    observation : (i : I) (s : S) → Id.Identity {A = G.G.Observation}
      (fst (lower i) s , fst (A.actual i) s) (G.evaluate i (sample s))
    observation i s = A.observation i s
