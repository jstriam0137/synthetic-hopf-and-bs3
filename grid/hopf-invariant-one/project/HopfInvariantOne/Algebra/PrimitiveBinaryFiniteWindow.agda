{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryFiniteWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Cubical.Data.Nat.Order using (_<_; <-trans; ≤-refl)
open import Cubical.Data.Bool.Base using (Bool)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.PrimitiveBinaryWindowComplexes as Complexes
import HopfInvariantOne.Algebra.PrimitiveBinaryWindowRow as Coeff
import HopfInvariantOne.Algebra.ColoredCobarNormalRows as Rows
import HopfInvariantOne.Algebra.FiniteCochainBiweight as Bi
import HopfInvariantOne.Comparison.Homology as H

module At (n : ℕ) (ks : Vec.Vec ℕ n) (w : ℕ → Bool) (m q : ℕ) (room : suc (suc q) < m) where
  open Complexes.At n ks w m q public using (module P; module Full; module F; module T; wt; module C; test; module B)
  middle-room : suc q < m
  middle-room = <-trans {l = suc q} {m = suc (suc q)} {n = m} ≤-refl room
  lower-room : q < m
  lower-room = <-trans {l = q} {m = suc q} {n = m} ≤-refl middle-room
  private module A = Rows.At T.A T.table AC.Scalars F.twice m using (differential)
  module I = Coeff.At n ks w m q (Bi.down test) (λ r → refl) lower-room using (ev; pos)
  module M = Coeff.At n ks w m (suc q) test (λ r → refl) middle-room using (ev; pos)
  module O = Coeff.At n ks w m (suc (suc q)) (Bi.up test) (λ r → refl) room using (ev; pos)

  chain : H.ChainMap B.P.complex P.sub
  chain .H.ChainMap.onIncoming = GroupEquiv→GroupHom I.ev
  chain .H.ChainMap.onMiddle = GroupEquiv→GroupHom M.ev
  chain .H.ChainMap.onOutgoing = GroupEquiv→GroupHom O.ev
  chain .H.ChainMap.incoming-square x = P.M.same (A.differential I.pos M.pos (x .fst))
  chain .H.ChainMap.outgoing-square x = P.O.same (A.differential M.pos O.pos (x .fst))
  module Map = H.Induced {source = B.P.complex} {target = P.sub} chain
  abstract
    equivalence : AbGroupEquiv B.HN.Homology Full.Homology
    equivalence = Map.homology-equivalence-from-middle-equiv (M.ev .fst .snd) (isEquiv→isSurjection (I.ev .fst .snd))
      (isMono→isInjective (GroupEquiv→GroupHom O.ev) (λ {x} {y} e → sym (retEq (O.ev .fst) x) ∙ cong (invEq (O.ev .fst)) e ∙ retEq (O.ev .fst) y))
