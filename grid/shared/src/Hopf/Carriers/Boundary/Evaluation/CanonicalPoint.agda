{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Boundary.Evaluation.CanonicalPoint where

open import Cubical.Foundations.Prelude hiding (lower)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Foundations.NormalizedCellOperators as Op
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.NormalizedHomotopyCorner as Corner
import Hopf.Foundations.NormalizedOperatorSquare as Square

module Shape {ℓx ℓb : Level} {X : Type ℓx} {B : Type ℓb} (ρ : X → B) where
  Cell : B → Type (ℓ-max ℓx ℓb)
  Cell v = Σ X (λ x → v ≡ ρ x)
  Observation = Σ B Cell

  record Packet : Type (ℓ-max ℓx ℓb) where
    field
      a b c d : B
      first : a ≡ b
      local : b ≡ c
      lower : a ≡ d
      upper : c ≡ d
      homotopy : PathP (λ k → first k ≡ upper (~ k)) lower local
      op : Cell c
      last : Cell d
      ops : PathP (λ i → Cell (upper i)) op last
  open Packet

  slide : {a b c : B} (p : a ≡ b) (q : b ≡ c) (k i : I) → B
  slide {a} p q k i = hfill (λ j → λ { (i = i0) → a ; (i = i1) → q j })
    (inS (p i)) k

  base : (t : Packet) → a t ≡ c t
  base t i = slide (first t) (local t) i1 i

  square : (t : Packet) → PathP (λ i → lower t i ≡ upper t i) (base t) refl
  square t i j = hfill
    (λ k → λ { (j = i0) → lower t i
             ; (j = i1) → slide (local t) (upper t) (i ∧ k) (i ∨ k)
             ; (i = i0) → slide (first t) (local t) k j
             ; (i = i1) → upper t (~ j ∨ k) })
    (inS (homotopy t j i)) i1

  boundaryCell : {a b : B} (p : a ≡ b) → Cell b → (k : I) → Cell (p k)
  boundaryCell p (x , f) k = x , compPath-filler' p f (~ k)

  evaluate : (i : I) → Packet → Observation
  evaluate i t = lower t i , hcomp
    (λ k → λ { (i = i0) → boundaryCell (base t) (op t) i0
             ; (i = i1) → boundaryCell refl (last t) k })
    (boundaryCell (square t i) (ops t i) i0)

module Evaluation {ℓx ℓb ℓs : Level} {X : Type ℓx} {B : Type ℓb} {S : Type ℓs}
  (unit : X → S) (ρ : X → B) where
  module G = Shape ρ
  module C = Corner.Structure unit ρ
  module O = Square.Structure unit ρ
  Map = NormalizedMap unit ρ
  module At {a b c d : Map} (first : a ≡ b) (local : b ≡ c) (lower : a ≡ d) (upper : c ≡ d)
    (homotopy : PathP (λ k → first k ≡ upper (~ k)) lower local)
    {op : Op.Operators unit ρ c} {last : Op.Operators unit ρ d}
    (ops : PathP (λ i → Op.Operators unit ρ (upper i)) op last) where
    packet : S → G.Packet
    G.Packet.a (packet s) = fst a s
    G.Packet.b (packet s) = fst b s
    G.Packet.c (packet s) = fst c s
    G.Packet.d (packet s) = fst d s
    G.Packet.first (packet s) k = fst (first k) s
    G.Packet.local (packet s) k = fst (local k) s
    G.Packet.lower (packet s) k = fst (lower k) s
    G.Packet.upper (packet s) k = fst (upper k) s
    G.Packet.homotopy (packet s) k i = fst (homotopy k i) s
    G.Packet.op (packet s) = fst op s
    G.Packet.last (packet s) = fst last s
    G.Packet.ops (packet s) i = fst (ops i) s

    actual = O.path lower upper (C.N.concatenate first local)
      (C.corner first local lower upper homotopy) ops
    observation : (i : I) (s : S) → Id.Identity {A = G.Observation}
      (fst (lower i) s , fst (actual i) s) (G.evaluate i (packet s))
    observation i s = Id.identity
