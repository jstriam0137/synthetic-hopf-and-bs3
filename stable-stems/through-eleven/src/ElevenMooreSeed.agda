{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenMooreSeed where

-- Retain both pointed nullhomotopies of the Moore test in the
-- eleventh stem. The resulting Toda class has a nonzero order-three
-- multiple before suspension, and its two outer arrows have period three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; botᵣ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import StableStems.Range using (module Stem)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.CircleExponents using (seven)
open import StemSeven.FourthStem using (eta-onto)
open import StemSeven.TripleSix using (twelve)
open import StemSeven.PrimaryAssembly using (α₃; α₃-period; α₃-nonzero)
open import StemSeven.FromThree using (S)
open import StemSeven.SixKernel using (E)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (six-injective)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import TripleConeTest using (d; C; q)
open import CellObstruction using (Null; free)
import CellPowers
import LiteralRise
import CircleLongMap
import TripleConeTest

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.SphereAction using (module Read)
open import SevenFibreHopf using (module Adj)
import Cubical.HITs.Truncation as Tr
import HigherStems.Toda as Toda
import TodaFromCone
import TodaRaise
import SuspendedClasses

G = π'Gr 13 (S₊∙ 3)

private
  module A = LiteralRise.From 9 (S₊∙ 3)
  module B = LiteralRise.From 12 (S₊∙ 6)
  V = π'Gr 11 (S₊∙ 5)
  W = π'Gr 12 (S₊∙ 6)
  h = fst (A.rise 2) α₃
  top = fst (A.rise 3) α₃
  module M = GroupStr (snd G)
  open IsGroupHom

  abstract
    liftable : fst (π'∘∙Hom 11 d) h ≡ 1π' 12
    liftable = ST.elim {B = λ x → fst (π'∘∙Hom 11 d) (fst step x) ≡ pos 3 ℤ[ V ]· fst step x}
      (λ _ → ST.isSetPathImplicit) (λ f → target-degree f 3) (fst (A.rise 1) α₃)
      ∙ sym (homPresℤ· (A.rise 2) α₃ (pos 3)) ∙ cong (fst (A.rise 2)) α₃-period
      ∙ pres1 (snd (A.rise 2))
      where
      step : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 10 (S₊∙ 4)) V
      step = suspMapπ'Hom {A = S₊∙ 4} 10

    live : ¬ (fst (B.rise 5) top ≡ 1π' 18)
    live e = α₃-nonzero (six-injective _ (sym (retEq u (fst E α₃))
      ∙ cong (invEq u) (e ∙ sym (pres1 (snd (Stem.stabilize 7 2)))) ∙ retEq u _))
      where
      u : fst (Stem.G 7 0) Cubical.Foundations.Equiv.≃ fst (Stem.G 7 2)
      u = fst (Stem.stabilize 7 2)

    eight : ¬ (fst (B.rise 5) (pos 8 ℤ[ W ]· top) ≡ 1π' 18)
    eight e = live (sym (snd (inverse 3 8 2 5 refl) (Stem.G 7 2) _ period)
      ∙ cong (pos 2 ℤ[ Stem.G 7 2 ]·_) (sym (homPresℤ· (B.rise 5) top (pos 8)) ∙ e)
      ∙ rUnitℤ· (Stem.G 7 2) (pos 2))
      where
      period : pos 3 ℤ[ Stem.G 7 2 ]· fst (B.rise 5) top ≡ 1π' 18
      period = sym (homPresℤ· (A.rise 8) α₃ (pos 3)) ∙ cong (fst (A.rise 8)) α₃-period
        ∙ pres1 (snd (A.rise 8))

    period : CellPowers.Period 24 (typ C)
    period = CellPowers.step 4 12 2 (fst d) (CellPowers.sphere 4 12 twelve) (seven eta-onto)

    -- The right factor of the unsuspended bracket is the twice
    -- suspended order-three mark from the seventh stem.
    representative : T.∥ Σ[ b ∈ (S₊∙ 12 →∙ S₊∙ 5) ] ∣ b ∣₂ ≡ h ∥₁
    representative = ST.elim {B = λ x → T.∥ Σ[ b ∈ (S₊∙ 12 →∙ S₊∙ 5) ] ∣ b ∣₂ ≡ x ∥₁}
      (λ _ → isProp→isSet T.squash₁) (λ b → T.∣ b , refl ∣₁) h

    based : (r : typ C → L) → T.∥ r (pt C) ≡ pt (Ω (S₊∙ 3)) ∥₁
    based r = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
      (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _)) (r (pt C)) _))

Seed : Type₀
Seed = Σ[ a ∈ (S₊∙ 6 →∙ S₊∙ 3) ] Σ[ b ∈ (S₊∙ 13 →∙ S₊∙ 6) ]
  Σ[ x ∈ fst G ] (pos 3 ℤ[ π'Gr 5 (S₊∙ 3) ]· ∣ a ∣₂ ≡ 1π' 6) × (∣ b ∣₂ ≡ top)
  × Toda.Bracket.Member a (degree 5 3) b x × (pos 3 ℤ[ G ]· (pos 8 ℤ[ G ]· x) ≡ 1π' 14)
  × (¬ (pos 8 ℤ[ G ]· x ≡ 1π' 14))

private
  module Build (r : C →∙ Ω (S₊∙ 3))
    (det : (g : S₊∙ 13 →∙ C) → Null (fst r ∘ fst g) →
      ∣ SuspendedClasses.up∙ 5 (q ∘∙ g) ∣₂ ≡ 1π' 18)
    (b : S₊∙ 12 →∙ S₊∙ 5) (beta : ∣ b ∣₂ ≡ h) where
    module Cone = TodaFromCone.Over d r
    module Br = Cone.With b
    module Send = TodaRaise.Loops (S₊∙ 2) 3 Cone.f b
    module Lower = Adj (S₊∙ 2) 4
    module Upper = Adj (S₊∙ 2) 12
    a = botᵣ {A = S₊∙ 2} 5 Cone.f
    β = suspMap 11 b

    abstract
      left : pos 3 ℤ[ π'Gr 5 (S₊∙ 3) ]· ∣ a ∣₂ ≡ 1π' 6
      left = sym (homPresℤ· Lower.up ∣ Cone.f ∣₂ (pos 3))
        ∙ cong (fst Lower.up) (sym (source-degree 4 3 Cone.f) ∙ cong ∣_∣₂ Cone.left)
        ∙ pres1 (snd Lower.up)

      top-β : ∣ β ∣₂ ≡ top
      top-β = cong (fst (suspMapπ'Hom {A = S₊∙ 5} 11)) beta

      null : T.∥ Br.J.Right ∥₁
      null = Iso.fun ST.PathIdTrunc₀Iso (cong (fst (π'∘∙Hom 11 d)) beta ∙ liftable)

    module Value (v : Br.J.Right) where
      y = Br.J.coextension v
      t = r ∘∙ y
      x = fst Upper.up ∣ t ∣₂

      abstract
        small : pos 24 ℤ[ G ]· x ≡ 1π' 14
        small = cong (pos 24 ℤ[ G ]·_) (sym (Read.pointed 12 t))
          ∙ T.rec (M.is-set _ _) (λ s → Sphere.from-null 12 (fst t) 24 (s ∘ fst y)) (period (fst r))

        nonzero : ¬ (pos 8 ℤ[ G ]· x ≡ 1π' 14)
        nonzero e = eight (cong (fst (B.rise 5))
          (cong (pos 8 ℤ[ W ]·_) (sym (cong ∣_∣₂ (Br.J.lift v) ∙ top-β))
            ∙ sym (source-degree 12 8 (q ∘∙ y)) ∙ cong ∣_∣₂ (∘∙-assoc q y (degree 12 8)))
          ∙ sym (B.compare 5 (q ∘∙ (y ∘∙ degree 12 8)))
          ∙ det (y ∘∙ degree 12 8) (free (t ∘∙ degree 12 8) (source-degree 12 8 t
            ∙ sym (Iso.ret (fst Upper.adj) _)
            ∙ cong (fst Upper.down) (homPresℤ· Upper.up ∣ t ∣₂ (pos 8) ∙ e)
            ∙ pres1 (snd Upper.down))))

        result : Seed
        result = a , β , M.inv x , left , top-β ,
          Send.send ∣ t ∣₂ (Br.member v) ,
          sym (multiply G (M.inv x) 3 8)
            ∙ presinv (snd (Torsion.scale G (π'-comm 12 {A = S₊∙ 3}) 24)) x
            ∙ cong M.inv small ∙ GroupTheory.inv1g G ,
          λ e → nonzero (cong (pos 8 ℤ[ G ]·_) (sym (GroupTheory.invInv G x))
            ∙ presinv (snd (Torsion.scale G (π'-comm 12 {A = S₊∙ 3}) 8)) (M.inv x)
            ∙ cong M.inv e ∙ GroupTheory.inv1g G)

abstract
  exists : T.∥ Seed ∥₁
  exists = T.rec2 T.squash₁ (λ { (w , detects) (b , e) →
    T.rec T.squash₁ (λ { (r , factor) → T.rec T.squash₁
      (λ p → let module L = Build (r , p) (λ g n → detects g (factor g n)) b e
             in T.map L.Value.result L.null) (based r) }) (CircleLongMap.factor w) })
    TripleConeTest.exists representative

  right-period : (b : S₊∙ 13 →∙ S₊∙ 6) → ∣ b ∣₂ ≡ top → pos 3 ℤ[ W ]· ∣ b ∣₂ ≡ 1π' 13
  right-period b e = cong (pos 3 ℤ[ W ]·_) e ∙ sym (homPresℤ· (A.rise 3) α₃ (pos 3))
    ∙ cong (fst (A.rise 3)) α₃-period ∙ pres1 (snd (A.rise 3))
