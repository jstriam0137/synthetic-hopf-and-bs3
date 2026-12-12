{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Principal.Cells.Components7 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Principal.Cells.Packet7 as Packet
import Hopf.Carriers.Principal.Cells.ValueBoundary7 as Values
import Hopf.Carriers.Principal.Cells.Unit7 as Units

module Construction {ℓ : Level} (C : Type ℓ) (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q) (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → C → Type ℓ) (propT : (p q : C) → isProp (T p q))
  (inside : (q p : C) → pr q p → (d : C) → T q d → T p d) (X : Type ℓ) where
  module B = Packet.Construction C pr le weak rank ident T propT inside X using (module S; module P; module B; module Solid)
  module S = B.S
  module P = B.P
  module Solid (solid : (p : C) → isEquiv (S.const9 (T p) {X = X})) where
    module K = B.Solid solid using (module At; module Q)
    module Q = K.Q
    module Vals = Values.Construction.Solid C pr le weak rank ident T propT inside X solid using (module At)
    module Hist = Units.Construction.Solid C pr le weak rank ident T propT inside X solid using (module At)
    module At (U V W : S.Region) (j : (p : C) → U p → V p)
      (d : P.TotalProgram7 V W) (inc : (p : C) → V p → W p)
      (fs : B.B.Selection V) (w : Q.Input V W d inc fs) where
      open K.At U V W j d inc fs w using (before; after)
      open Vals.At U V W j d inc fs w using (valueLine)
      open Hist.At U V W j d inc fs w using (unitLine)
      valueRight : (i : I) (s : S.Cochain9 W X) (a : I) → Id.Identity {A = S.Cochain7 U X}
        (valueLine i s a) (fst (after i) s)
      valueRight i s a = Id.identity {x = fst (after i) s}
      value : (i : I) (s : S.Cochain9 W X) → Id.Identity {A = S.Cochain7 U X}
        (S.res7 {U = U} {V = V} j {X = X} (fst (before i) s)) (fst (after i) s)
      value i s = valueRight i s i0
      unitRight : (i : I) (x : X) (h a : I) → Id.Identity {A = S.Cochain7 U X}
        (unitLine i x h a) (snd (after i) x h)
      unitRight i x h a = Id.identity {x = snd (after i) x h}
      unit : (i : I) (x : X) (h : I) → Id.Identity {A = S.Cochain7 U X}
        (S.res7 {U = U} {V = V} j {X = X} (snd (before i) x h)) (snd (after i) x h)
      unit i x h = unitRight i x h i0
