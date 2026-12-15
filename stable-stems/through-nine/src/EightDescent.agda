{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightDescent where

-- Suspension out of S⁸ and the octonionic Hopf splitting.

module Suspension where
  -- For J₂(S⁸) the attaching sphere maps to the Whitehead square of
  -- the identity. Its integral Hopf invariant is ±2, so the attaching
  -- column on π₁₅ is injective. The James sequence then lifts all of
  -- π₁₇(S⁹) through the suspension of π₁₆(S⁸).

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.GroupoidLaws
  open import Cubical.Data.Int using (ℤ; pos; abs; ·IdR; ·rCancel)
  open import Cubical.Data.Nat.Properties using (snotz)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn using (S₊; S₊∙; σS)
  open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
  open import Cubical.HITs.Join using (join; inl; inr; push)
  open import Cubical.HITs.Wedge using (fold⋁)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (GroupHomℤ→ℤPres·)
  open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
  import HopfKernel.Brunerie as Whitehead
  import HopfKernel.WhiteheadSquare as Square
  import StemSeven.JamesStage as James
  import StemSeven.LowerRims as Rims

  A₇ A₈ A₉ : Group₀
  A₇ = π'Gr 14 (S₊∙ 7)
  A₈ = π'Gr 15 (S₊∙ 8)
  A₉ = π'Gr 16 (S₊∙ 9)

  E₇ = suspMapπ'Hom {A = S₊∙ 7} 14
  E₈ = suspMapπ'Hom {A = S₊∙ 8} 15

  private
    module W = Whitehead.Critical 6
    module M = James.At 6
    module R = Rims.At 6 14 (6 , refl) (7 , refl)
    project : M.Q.fib →∙ S₊∙ 8
    project = fst , refl

    -- Fold the actual wedge boundary into the pointed Whitehead formula.
    pre = [_∣_]-pre {n = 7} {m = 7} (idfun∙ (S₊∙ 8)) (idfun∙ (S₊∙ 8))
    fold : (x : join (S₊ 7) (S₊ 7)) → fold⋁ (M.J₂.W x) ≡ fst pre x
    fold (inl x) = refl
    fold (inr x) = refl
    fold (push a b i) j = path j i
      where
      path : cong (fold⋁ ∘ M.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
      path = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
        ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

    H = GroupHom-HopfInvariant-π' 6
    D = GroupEquiv→GroupHom (degree-basis 14)
    c = compGroupHom (compGroupHom D R.column) H

    abstract
      rim : project ∘∙ M.rim ≡ W.w
      rim = ΣPathP (funExt (fold ∘ sphere→Join 7 7) , refl)

      generator : fst c (pos 1) ≡ fst H W.square
      generator = cong (λ z → fst H (fst R.column z)) (degree-basis-at-one 14)
        ∙ cong (λ f → fst H ∣ f ∣₂) (cong (project ∘∙_) (∘∙-idˡ M.rim) ∙ rim)

      injective : isInjective R.column
      injective x null = sym (secEq (fst (degree-basis 14)) x) ∙ cong (fst D)
        (·rCancel (fst c (pos 1)) z (pos 0)
          (sym (GroupHomℤ→ℤPres· c z (pos 1)) ∙ cong (fst c) (·IdR z)
            ∙ cong (λ t → fst H (fst R.column t)) (secEq (fst (degree-basis 14)) x)
            ∙ cong (fst H) null ∙ IsGroupHom.pres1 (snd H))
          (λ p → snotz (sym Square.Eight.whitehead-invariant ∙ cong abs (sym generator ∙ p))))
        ∙ IsGroupHom.pres1 (snd D)
        where
        z : ℤ
        z = invEq (fst (degree-basis 14)) x

  abstract
    onto : isSurjective E₈
    onto = R.onto injective

module Hopf where
  -- Split off the suspension of π₁₅(S⁷) in π₁₆(S⁸). The residual term
  -- comes from π₁₆(S¹⁵) by the octonionic projection. We use its spherical
  -- fiber only to recognize a canonical map as an equivalence.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.Isomorphism using (Iso; invIso)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Nat.Base using (suc)
  open import Cubical.Data.Fin.Base using (Fin)
  import Cubical.Data.Empty as Empty
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (toSuspPointed)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
  open import Cubical.Homotopy.Group.Base
  open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻; botᵣIso; bot□; hom-botᵣ⁻'; suspMap)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Exact using (SES→isEquiv)
  open import Cubical.Algebra.Group.Instances.Unit using (isContr→≡UnitGroup)
  open import HopfStable.Connectivity using (connected-pi'-contractible)
  open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
  open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)
  import StemSeven.SphereRecognition as Recognition
  open import StableStems.ClassicalLow using (first; first-at-one; module H)
  open import SuspendedEtaChain using (η₃)
  open Suspension using (A₇; A₈; E₇)

  η₁₅ = H.suspend η₃ 12

  private
    S = S₊∙ 7
    T = Ω (S₊∙ 8)
    unit = toSuspPointed S
    module A = GroupStr (snd A₈)

    module At {X Y : Pointed₀} (u : X →∙ Y) where
      module L = π'LES u
      abstract
        induces : isConnected 9 (typ L.fib) → isEquiv (fst (π'∘∙Hom 6 u))
        induces connected = SES→isEquiv
          (isContr→≡UnitGroup (connected-pi'-contractible {A = L.fib} 6 connected))
          (isContr→≡UnitGroup (connected-pi'-contractible {A = L.fib} 5
            (isConnectedSubtr 8 1 connected)))
          (L.fib→A 6) (L.A→B 6) (L.B→fib 5)
          (L.Ker-A→B⊂Im-fib→A 6) (L.Ker-B→fib⊂Im-A→B 5)

    abstract
      unit-iso : isEquiv (fst (π'∘∙Hom 6 unit))
      unit-iso = At.induces unit
        (isConnectedSubtr 9 5 (isConnectedσ 6 {A = S} (sphereConnected 7) (pt T)))

      first-cases : (z : π' 16 (S₊∙ 15)) → (z ≡ 1π' 16) ⊎ (z ≡ ∣ η₁₅ ∣₂)
      first-cases z = cases (invEq e z) (secEq e z)
        where
        e : Fin 2 ≃ π' 16 (S₊∙ 15)
        e = fst (first 12)
        cases : (a : Fin 2) → fst e a ≡ z → (z ≡ 1π' 16) ⊎ (z ≡ ∣ η₁₅ ∣₂)
        cases (0 , tt) p = inl (sym p ∙ IsGroupHom.pres1 (snd (first 12)))
        cases (1 , tt) p = inr (sym p ∙ first-at-one 12)
        cases (suc (suc _) , f) _ = Empty.rec f

    adj : GroupIso A₈ (π'Gr 14 T)
    fst adj = ST.setTruncIso (invIso (botᵣIso {A = S} 15))
    snd adj = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      (λ f g → cong ∣_∣₂ (hom-botᵣ⁻' {A = S} 14 f g)))
    to-loop = GroupIso→GroupHom adj

  module On (σ : S₊∙ 15 →∙ S₊∙ 8) (s : PT.∥ π'LES.fib σ ≃∙ S ∥₁) where
    ση = ∣ σ ∘∙ η₁₅ ∣₂

    private
      F = π'LES.fib σ
      β : T →∙ F
      β = boundary σ
      module Q = π'LES β
      module K = BoundaryFiber σ
      module D = GroupStr (snd (π'Gr 14 F))

      abstract
        beta-iso : isEquiv (fst (π'∘∙Hom 6 β))
        beta-iso = At.induces β (isConnectedRetractFromIso 9
          (equivToIso (fst K.canonical-equivalence))
          (isConnectedSubtr 9 6 (isConnectedPath 15 (sphereConnected 15) _ _)))

        recognize : isEquiv (fst (β ∘∙ unit))
        recognize = Recognition.On.recognizes 6 F (β ∘∙ unit) s
          (subst isEquiv (funExt (ST.elim (λ _ → ST.isSetPathImplicit)
            (λ u → cong ∣_∣₂ (sym (∘∙-assoc β unit u)))))
            (snd (compEquiv (fst (π'∘∙Hom 6 unit) , unit-iso) (fst (π'∘∙Hom 6 β) , beta-iso))))

      chart : S ≃∙ F
      chart = (fst (β ∘∙ unit) , recognize) , snd (β ∘∙ unit)
      coord = fst (π'Iso 14 chart)
      read = compGroupHom to-loop (Q.A→B 14)
      post = π'∘∙Hom 15 σ
      high = ST.setTruncIso (botᵣIso {A = S₊∙ 14} 15)

      -- The suspension unit identifies the first coordinate.
      abstract
        section : (t : fst A₇) → fst read (fst E₇ t) ≡ fst coord t
        section = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (cong (β ∘∙_) (cong (botᵣ⁻ {A = S} 15) (bot□ 14 u)
            ∙ Iso.ret (botᵣIso {A = S} 15) (unit ∘∙ u)) ∙ sym (∘∙-assoc β unit u))

        -- The actual fiber of β is ΩS¹⁵, compatibly with Ωσ.
        natural : (z : π' 16 (S₊∙ 15)) →
          fst to-loop (fst post z) ≡ fst (π'∘∙Hom 14 (Ω→ σ)) (Iso.inv high z)
        natural = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
            (funExt (λ x → Ω→∘ σ u (fst (toSuspPointed (S₊∙ 15)) x))))

        align : (v : π' 15 Q.fib) →
          fst (π'∘∙Hom 14 (Ω→ σ)) (fst (fst (π'Iso 14 K.canonical-equivalence)) v)
            ≡ fst (Q.fib→A 14) v
        align = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
          (sym (∘∙-assoc (Ω→ σ) (≃∙map K.canonical-equivalence) u)
            ∙ cong (_∘∙ u) K.projection-square)

        -- Conversely, postcomposition by σ lands in the kernel.
        zero-on-post : (z : π' 16 (S₊∙ 15)) → isInKer read (fst post z)
        zero-on-post z = Q.Im-fib→A⊂Ker-A→B 14 (fst to-loop (fst post z))
          PT.∣ invEq e (Iso.inv high z) ,
            sym (align (invEq e (Iso.inv high z)))
            ∙ cong (fst (π'∘∙Hom 14 (Ω→ σ))) (secEq e (Iso.inv high z))
            ∙ sym (natural z) ∣₁
          where
          e : π' 15 Q.fib ≃ π' 15 (Ω (S₊∙ 15))
          e = fst (π'Iso 14 K.canonical-equivalence)

        exact : (x : fst A₈) → isInKer read x → isInIm post x
        exact x null = PT.map (λ { (v , p) → recover v p })
          (Q.Ker-A→B⊂Im-fib→A 14 (fst to-loop x) null)
          where
          recover : (v : π' 15 Q.fib) → fst (Q.fib→A 14) v ≡ fst to-loop x →
            Σ[ z ∈ π' 16 (S₊∙ 15) ] (fst post z ≡ x)
          recover v p = Iso.fun high w , sym (Iso.ret (fst adj) _)
            ∙ cong (Iso.inv (fst adj)) (natural (Iso.fun high w)
              ∙ cong (fst (π'∘∙Hom 14 (Ω→ σ))) (Iso.ret high w) ∙ align v ∙ p)
            ∙ Iso.ret (fst adj) x
            where
            w : π' 15 (Ω (S₊∙ 15))
            w = fst (fst (π'Iso 14 K.canonical-equivalence)) v

        residual : (u : fst A₈) → isInKer read u → PT.∥ (u ≡ A.1g) ⊎ (u ≡ ση) ∥₁
        residual u null = PT.map (λ { (z , p) → cases z p (first-cases z) }) (exact u null)
          where
          cases : (z : π' 16 (S₊∙ 15)) → fst post z ≡ u →
            (z ≡ 1π' 16) ⊎ (z ≡ ∣ η₁₅ ∣₂) → (u ≡ A.1g) ⊎ (u ≡ ση)
          cases z p (inl l) = inl (sym p ∙ cong (fst post) l ∙ IsGroupHom.pres1 (snd post))
          cases z p (inr r) = inr (sym p ∙ cong (fst post) r)

    coordinate : fst A₈ → fst A₇
    coordinate x = invEq coord (fst read x)

    abstract
      retract : (t : fst A₇) → coordinate (fst E₇ t) ≡ t
      retract t = cong (invEq coord) (section t) ∙ retEq coord t

      coordinate-shift : (x : fst A₈) → coordinate (x A.· ση) ≡ coordinate x
      coordinate-shift x = cong (invEq coord) (IsGroupHom.pres· (snd read) x ση
        ∙ cong (fst read x D.·_) (zero-on-post ∣ η₁₅ ∣₂) ∙ D.·IdR _)

      split : (x : fst A₈) →
        PT.∥ Σ[ t ∈ fst A₇ ] ((x ≡ fst E₇ t) ⊎ (x ≡ fst E₇ t A.· ση)) ∥₁
      split x = PT.map (λ { (inl p) → coordinate x , inl (undo ∙ cong (a A.·_) p ∙ A.·IdR a)
                            ; (inr p) → coordinate x , inr (undo ∙ cong (a A.·_) p) })
        (residual (A.inv a A.· x)
          (IsGroupHom.pres· (snd read) (A.inv a) x
            ∙ cong (D._· fst read x) (IsGroupHom.presinv (snd read) a
              ∙ cong D.inv (section (coordinate x) ∙ secEq coord (fst read x)))
            ∙ D.·InvL (fst read x)))
        where
        a : fst A₈
        a = fst E₇ (coordinate x)
        undo : x ≡ a A.· (A.inv a A.· x)
        undo = sym (A.·Assoc _ _ _ ∙ cong (A._· x) (A.·InvR a) ∙ A.·IdL x)

module Decomposition where
  -- E₈ is onto, and every element of A₈ is a suspension from A₇
  -- up to the single correction σ₈η₁₅. Here Aₙ denotes πₙ₊₈(Sⁿ).
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Sum.Base using (_⊎_; map)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open Suspension public using (A₇; A₈; A₉; E₇; E₈; onto)
  open Hopf public using (η₁₅)
  import BS3OctonionicProjection as Oct

  σ₈ = Oct.projection
  private module O = Hopf.On σ₈ PT.∣ Oct.pointed-fibre ∣₁
  open O public using (coordinate; coordinate-shift; retract; split) renaming (ση to ση₈)

  private module A = GroupStr (snd A₈)

  abstract
    descend : (x : fst A₉) → PT.∥ Σ[ t ∈ fst A₇ ]
      ((x ≡ fst E₈ (fst E₇ t)) ⊎ (x ≡ fst E₈ (fst E₇ t A.· ση₈))) ∥₁
    descend x = PT.rec PT.squash₁ (λ { (v , q) → PT.map (λ { (t , p) →
      t , map (λ a → sym q ∙ cong (fst E₈) a) (λ b → sym q ∙ cong (fst E₈) b) p })
      (split v) }) (onto x)

module Product where
  -- The two summands of π₁₆(S⁸) are the suspension of π₁₅(S⁷) and the
  -- order-two class σ₈η₁₅. The fiber coordinate reads off the former.
  -- Nonvanishing of the latter follows after two suspensions.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Functions.Embedding using (injEmbedding)
  open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Data.Sum.Base using (inl; inr)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import StableStems.ClassicalLow using (first)
  open import StableStems.Range using (module Stem)
  import StemSeven.Cyclic120 as Cyclic
  import MarkedProducts as Stable
  open Decomposition public using (A₇; A₈; E₇; E₈; σ₈; η₁₅; ση₈; coordinate)
  open Decomposition using (retract; coordinate-shift; split)
  open import SplitKernel public using (C₂)

  private
    module A = GroupStr (snd A₇)
    module B = GroupStr (snd A₈)
    module C = GroupStr (snd C₂)
    open IsGroupHom
    E₉ = suspMapπ'Hom {A = S₊∙ 9} 16

  abstract
    stable-ση : fst E₉ (fst E₈ ση₈) ≡ Stable.ση
    stable-ση = cong (fst E₉) (cong ∣_∣₂ (suspend-composite-at 14 15 σ₈ η₁₅))
      ∙ cong ∣_∣₂ (suspend-composite-at 15 16 (suspMap 14 σ₈) (suspMap 15 η₁₅))

    nonzero : ¬ (ση₈ ≡ 1π' 16)
    nonzero p = Stable.ση-nonzero (sym stable-ση
      ∙ cong (fst E₉) (cong (fst E₈) p ∙ pres1 (snd E₈)) ∙ pres1 (snd E₉))

    twice : pos 2 ℤ[ A₈ ]· ση₈ ≡ 1π' 16
    twice = sym (homPresℤ· post ∣ η₁₅ ∣₂ (pos 2))
      ∙ cong (fst post) (Cyclic.Chart.period 1 (Stem.G 1 12) (first 12) ∣ η₁₅ ∣₂)
      ∙ pres1 (snd post)
      where
      post : GroupHom (Stem.G 1 12) A₈
      post = π'∘∙Hom 15 σ₈

  private
    module I = Stable.Involution A₈ ση₈ nonzero twice
    s = fst I.inclusion
    e = fst E₇

    interchange : (a b c d : fst A₈) → (a B.· c) B.· (b B.· d) ≡ (a B.· b) B.· (c B.· d)
    interchange a b c d = sym (B.·Assoc a c (b B.· d))
      ∙ cong (a B.·_) (B.·Assoc c b d ∙ cong (B._· d) (π'-comm 14 c b) ∙ sym (B.·Assoc b c d))
      ∙ B.·Assoc a b (c B.· d)

  hom : GroupHom (DirProd A₇ C₂) A₈
  fst hom (a , b) = e a B.· s b
  snd hom = makeIsGroupHom λ { (a , b) (c , d) →
    cong₂ B._·_ (pres· (snd E₇) a c) (pres· (snd I.inclusion) b d)
    ∙ interchange (e a) (s b) (e c) (s d) }

  private
    abstract
      base : (a : fst A₇) → fst hom (a , C.1g) ≡ e a
      base a = cong (e a B.·_) (pres1 (snd I.inclusion)) ∙ B.·IdR _

      read : (a : fst A₇) (b : fst C₂) → coordinate (fst hom (a , b)) ≡ a
      read a = ℤ/2-elim {A = λ b → coordinate (fst hom (a , b)) ≡ a}
        (cong coordinate (base a) ∙ retract a) (coordinate-shift (e a) ∙ retract a)

      injective : isMono hom
      injective {a , b} {c , d} p = ≡-× same
        (I.injective {b} {d} (GroupTheory.·CancelL A₈ (e a)
          (p ∙ cong (λ z → e z B.· s d) (sym same))))
        where
        same : a ≡ c
        same = sym (read a b) ∙ cong coordinate p ∙ read c d

      onto : isSurjective hom
      onto x = PT.map (λ { (a , inl p) → (a , C.1g) , base a ∙ sym p
                         ; (a , inr p) → (a , (1 , tt)) , sym p }) (split x)

  equivalence : GroupEquiv (DirProd A₇ C₂) A₈
  fst equivalence = fst hom , isEmbedding×isSurjection→isEquiv
    (injEmbedding B.is-set injective , onto)
  snd equivalence = snd hom

  abstract
    first-axis : (a : fst A₇) → fst (fst equivalence) (a , C.1g) ≡ fst E₇ a
    first-axis = base

    second-axis : fst (fst equivalence) (A.1g , (1 , tt)) ≡ ση₈
    second-axis = cong (B._· ση₈) (pres1 (snd E₇)) ∙ B.·IdL _

    first-coordinate : (a : fst A₇) (b : fst C₂) →
      coordinate (fst (fst equivalence) (a , b)) ≡ a
    first-coordinate = read

open Decomposition public
